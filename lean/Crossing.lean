module
public import Surject
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Induction

/-! A crossing proof for the skew kernel.
Words need not be reduced. The only data concern single letters,
star commutators, and the order in which two labels cross. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Crossing
open Eliminate
open scoped Classical
variable {G S I : Type} [Group G]

def pull (g : G) (x : G → ℤ) (h : G) : ℤ := x (g*h)
def eval (swap : S → G) : List S → G
  | [] => 1
  | a :: u => swap a * eval swap u

theorem eval_append (swap : S → G) (u v : List S) :
    eval swap (u ++ v) = eval swap u * eval swap v := by
  induction u with
  | nil => simp [eval]
  | cons s u ih => simp [eval,ih,mul_assoc]

structure System (G S I : Type) [Group G] where
  swap : S → G
  left : S → I
  right : S → I
  move : G → I → I
  id_move : ∀ i, move 1 i = i
  cat : ∀ u v i, move (u*v) i = move u (move v i)
  generate : ∀ g, ∃ w, eval swap w = g
  cross : ∀ w, eval swap w ≠ 1 →
    ∃ u s v, w = u ++ (s :: v) ∧
      move (eval swap w) (move (eval swap u) (left s)) = move (eval swap u) (right s)
  Good : (G → ℤ) → Prop
  stable : Stable Good
  skew_one : ∀ x, Good x → x 1 = 0
  L : I → (G → ℤ) → G → ℤ
  linear : ∀ i a x, L i (fun g => a * x g) = fun g => a * L i x g
  plus : ∀ i x y, L i (fun g => x g + y g) = fun g => L i x g + L i y g
  inv : ∀ i x, Good x → Good (L i x)
  comm : ∀ i x, Good x → ∀ g, L i (pull g x) 1 = L i x g
  through : ∀ s i, ∃ a : ℤ, ∀ x, L i (pull (swap s) x) =
    fun g => pull (swap s) (L (move (swap s) i) x) g + a * x g
  inj : ∀ s, Function.Injective (fun x g => L (left s) x g - L (right s) x g)

namespace System
variable (B : System G S I)
abbrev atWord := eval B.swap

/-- Linear combinations of good functions translated by words shorter than k. -/
inductive Short (k : ℕ) : (G → ℤ) → Prop
  | zero : Short k (fun _ => 0)
  | atom (u : List S) (x : G → ℤ) (hu : u.length < k) (hx : B.Good x) :
      Short k (pull (B.atWord u) x)
  | plus {x y} : Short k x → Short k y → Short k (fun g => x g + y g)
  | scale (a : ℤ) {x} : Short k x → Short k (fun g => a*x g)

theorem shortStable (k) : Stable (B.Short k) where
  zero := .zero
  add := Short.plus
  neg := by
    intro x hx
    simpa using Short.scale (-1) hx

theorem mono {k l} (le : k ≤ l) {z} (hz : B.Short k z) : B.Short l z := by
  induction hz with
  | zero => exact .zero
  | atom u x hu hx => exact .atom u x (lt_of_lt_of_le hu le) hx
  | plus _ _ a b => exact .plus a b
  | scale a _ ih => exact .scale a ih

theorem pull_cat (u v : List S) (x) :
    pull (B.atWord (u++v)) x = pull (B.atWord v) (pull (B.atWord u) x) := by
  funext g
  simp only [atWord,eval_append,pull,mul_assoc]

theorem grow (s : S) {k z} (hz : B.Short k z) :
    B.Short (k+1) (pull (B.swap s) z) := by
  induction hz with
  | zero => exact .zero
  | atom u x hu hx =>
    have hh : B.atWord [s] = B.swap s := by simp [atWord,eval]
    rw [← hh,← pull_cat]
    exact .atom _ _ (by simpa) hx
  | plus _ _ a b => exact .plus a b
  | scale a _ ih => exact .scale a ih

theorem slide (u : List S) {x} (hx : B.Good x) (i : I) :
    ∃ z, B.Short u.length z ∧ B.L i (pull (B.atWord u) x) =
      fun g => pull (B.atWord u) (B.L (B.move (B.atWord u) i) x) g + z g := by
  induction u using List.reverseRecOn generalizing i with
  | nil =>
    have e (y : G → ℤ) : pull 1 y = y := funext fun g => congrArg y (one_mul g)
    exact ⟨_,.zero,by simp [atWord,eval,e,B.id_move]⟩
  | append_singleton u s ih =>
    obtain ⟨a,ha⟩ := B.through s i
    obtain ⟨z,hz,h⟩ := ih (B.move (B.swap s) i)
    have hs : B.Short (u.length+1) (pull (B.atWord u) x) :=
      .atom _ _ (Nat.lt_succ_self _) hx
    refine ⟨_,by simpa only [List.length_append,List.length_singleton] using
      (Short.plus (B.grow s hz) (Short.scale a hs)),?_⟩
    have hh : B.atWord [s] = B.swap s := by simp [atWord,eval]
    have hc : B.atWord (u++[s]) = B.atWord u * B.swap s := by
      simp only [atWord,eval_append,eval,mul_one]
    rw [B.pull_cat,hh,ha,h,hc,B.cat]
    funext g
    simp only [pull,mul_assoc,add_assoc]

theorem shift (i : I) {k z} (h : B.Short k z) : B.Short k (B.L i z) := by
  induction h with
  | zero =>
    have e := B.linear i 0 (fun _ => 0)
    simp only [zero_mul] at e
    rw [e]; exact .zero
  | atom u x hu hx =>
    obtain ⟨w,hw,e⟩ := B.slide u hx i
    rw [e]
    exact .plus (.atom _ _ hu (B.inv _ _ hx)) (B.mono hu.le hw)
  | plus _ _ a b => rw [B.plus]; exact .plus a b
  | scale a _ ih => rw [B.linear]; exact .scale a ih

def Spot (u : List S) (y : G → ℤ) : Prop :=
  ∃ x z, B.Good x ∧ B.Short u.length z ∧ y =
    fun g => pull (B.atWord u) x g + z g

theorem includes (u) {x} (hx : B.Good x) : B.Spot u (pull (B.atWord u) x) :=
  ⟨_,_,hx,.zero,by simp⟩

theorem spotStable (u) : Stable (B.Spot u) where
  zero := ⟨_,_,B.stable.zero,.zero,by simp [pull]⟩
  add := by
    rintro _ _ ⟨x,z,hx,hz,rfl⟩ ⟨y,w,hy,hw,rfl⟩
    refine ⟨_,_,B.stable.add hx hy,.plus hz hw,?_⟩
    funext g
    unfold pull; ring
  neg := by
    rintro _ ⟨x,z,hx,hz,rfl⟩
    refine ⟨_,_,B.stable.neg hx,(B.shortStable _).neg hz,?_⟩
    funext g
    unfold pull; ring

theorem inSpot (i : I) {u y} (hy : B.Spot u y) : B.Spot u (B.L i y) := by
  rcases hy with ⟨x,z,hx,hz,rfl⟩
  obtain ⟨w,hw,e⟩ := B.slide u hx i
  refine ⟨_,_,B.inv (B.move (B.atWord u) i) _ hx,.plus hw (B.shift i hz),?_⟩
  rw [B.plus,e]
  simp only [add_assoc]

def delta (s : S) (x : G → ℤ) (g) := B.L (B.left s) x g - B.L (B.right s) x g

theorem closed (u s) : Closed (B.delta s) (B.Spot u) where
  inv _ h := (B.spotStable _).sub (B.inSpot _ h) (B.inSpot _ h)
  linear a x := by
    funext g
    simp only [delta,B.linear,mul_sub]
  plus x y := by
    funext g
    simp only [delta,B.plus]
    ring
  inj := B.inj s

def Prev (m : ℕ) : Prop := ∀ u : List S,
  u.length < m → ∀ x, B.Good x → x (B.atWord u) = 0

theorem kill (u v : List S) (ih : B.Prev (u++v).length)
    {z} (hz : B.Short u.length z) : z (B.atWord v) = 0 := by
  induction hz with
  | zero => rfl
  | atom w x hw hx =>
    have q := ih (w++v) (by simpa using hw) x hx
    simpa only [pull,atWord,eval_append] using q
  | plus _ _ a b => simp only [a,b,add_zero]
  | scale a _ ih => simp only [ih,mul_zero]

theorem diagonal (w : List S) (ih : B.Prev w.length) {x} (hx : B.Good x) (i) :
    B.L (B.move (B.atWord w) i) x (B.atWord w) = B.L i x (B.atWord w) := by
  obtain ⟨z,hz,e⟩ := B.slide w hx i
  have eq := congrFun e (1:G)
  have h : z 1 = 0 := B.kill w [] (by simpa) hz
  rw [B.comm i x hx] at eq
  simpa only [pull,mul_one,h,add_zero] using eq.symm

theorem atTail (u v : List S) (ih : B.Prev (u++v).length)
    {x z} (hx : B.Good x) (hz : B.Short u.length z) (i) :
    B.L i (fun g => pull (B.atWord u) x g + z g) (B.atWord v) =
      B.L (B.move (B.atWord u) i) x (B.atWord (u++v)) := by
  obtain ⟨w,hw,e⟩ := B.slide u hx i
  rw [B.plus,e]
  dsimp only
  rw [B.kill u v ih (B.shift i hz),B.kill u v ih hw]
  simp only [atWord,pull,eval_append,add_zero]

theorem vanish [Fintype G] (u v : List S) (s : S)
    (ih : B.Prev (u++v).length)
    (crossing : B.move (B.atWord (u++v)) (B.move (B.atWord u) (B.left s)) =
      B.move (B.atWord u) (B.right s))
    {x} (hx : B.Good x) : x (B.atWord (u++v)) = 0 := by
  obtain ⟨a,ha,y,hy,he⟩ := ontoAux (B.closed u s) (B.spotStable u) (B.includes u hx)
  have h : B.delta s y (B.atWord v) = 0 := by
    obtain ⟨t,z,ht,hz,rfl⟩ := hy
    unfold delta
    rw [B.atTail _ _ ih ht hz,B.atTail _ _ ih ht hz,← crossing,
      B.diagonal _ ih ht,sub_self]
  rw [he] at h
  have eq := (mul_eq_zero.mp h).resolve_left ha.ne'
  simpa only [pull,atWord,eval_append] using eq

theorem rank [Fintype G] (x) (hx : B.Good x) (g) : x g = 0 := by
  suffices ∀ m, B.Prev m by
    obtain ⟨w,rfl⟩ := B.generate g
    exact this (w.length+1) w (Nat.lt_succ_self _) x hx
  intro m
  induction m with
  | zero => intro w h; omega
  | succ m ih =>
    intro w hw y hy
    by_cases q : B.atWord w = 1
    · rw [q]; exact B.skew_one y hy
    obtain ⟨u,s,v,rfl,hc⟩ := B.cross w q
    exact B.vanish u (s::v) s (fun z hz => ih z (by omega)) hc hy

#print axioms slide
#print axioms diagonal
#print axioms vanish
#print axioms rank
end System
end SupportedSwap.Crossing
