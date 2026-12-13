module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

/-! Integer elimination without any choice of bases or denominators.
If a collection of signed row vectors separates integer column vectors,
then its integral span contains a positive multiple of each unit vector.
This lemma uses neither object sets nor an equality of their sizes. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Eliminate
open Finset
open scoped Classical
variable {V : Type}

structure Stable (P : (V → ℤ) → Prop) : Prop where
  zero : P (fun _ => 0)
  add : ∀ {u v}, P u → P v → P (fun i => u i + v i)
  neg : ∀ {u}, P u → P (fun i => -u i)

theorem Stable.scale {P : (V → ℤ) → Prop} (s : Stable P)
    {v} (hv : P v) (a : ℤ) : P (fun i => a * v i) := by
  have pos : ∀ n : ℕ, P (fun i => (n:ℤ) * v i) := by
    intro n
    induction n with
    | zero => simpa using s.zero
    | succ n ih => simpa [add_mul] using s.add ih hv
  cases a with
  | ofNat n => exact pos n
  | negSucc n =>
    have hn : Int.negSucc n = -((n+1:ℕ):ℤ) := by omega
    rw [hn]; simpa only [neg_mul] using s.neg (pos (n+1))

theorem Stable.sub {P : (V → ℤ) → Prop} (s : Stable P)
    {v w} (hv : P v) (hw : P w) : P (fun i => v i - w i) := by
  simpa only [sub_eq_add_neg] using s.add hv (s.neg hw)

variable [Fintype V]

def dot (u x : V → ℤ) : ℤ := ∑ i, u i * x i
def unit (k i : V) : ℤ := if i=k then 1 else 0

theorem point (y : V → ℤ) (k : V) : dot y (unit k) = y k := by
  simp [dot,unit]

def comb (a : ℤ) (u : V → ℤ) (b : ℤ) (w : V → ℤ) (i : V) : ℤ := a*u i - b*w i

theorem left (a b : ℤ) (u v x : V → ℤ) :
    dot (comb a u b v) x = a * dot u x - b * dot v x := by
  simp only [dot, comb, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

theorem right (a b : ℤ) (u v x : V → ℤ) :
    dot x (comb a u b v) = a * dot x u - b * dot x v := by
  simp only [dot, comb, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · apply sum_congr rfl
    intros
    ring
  · apply sum_congr rfl
    intros
    ring

/-- Localized extension of an orthogonality test on a specified coordinate set. -/
theorem separation (S : Finset V) (P : (V → ℤ) → Prop) (s : Stable P)
    (z : V → ℤ)
    (h : ∀ x : V → ℤ, (∀ i ∉ S, x i = 0) → (∀ y, P y → dot y x = 0) → dot z x = 0) :
    ∃ a : ℤ, 0 < a ∧ ∃ y, P y ∧ ∀ i ∈ S, y i = a*z i := by
  induction S using Finset.induction_on generalizing P z with
  | empty => exact ⟨1,by decide,_,s.zero,by simp⟩
  | @insert k S _ ih =>
    by_cases has : ∃ p, P p ∧ 0 < p k
    · obtain ⟨p,hp,hk⟩ := has
      let Q := fun y : V → ℤ => P y ∧ y k = 0
      have q : Stable Q :=
        ⟨⟨s.zero,rfl⟩, fun {_ _} hu hv => ⟨s.add hu.1 hv.1, by simp [hu.2,hv.2]⟩,
          fun {_} hu => ⟨s.neg hu.1,by simp [hu.2]⟩⟩
      have lift : ∀ x : V → ℤ, (∀ i ∉ S, x i = 0) → (∀ y, Q y → dot y x = 0) →
          dot (comb (p k) z (z k) p) x = 0 := by
        intro x hx hxq
        have eq (y : V → ℤ) : dot (comb (p k) y (y k) p) x =
            dot y (comb (p k) x (dot p x) (unit k)) := by
          rw [left, right, point, mul_comm (dot p x)]
        rw [eq]
        apply h
        · intro i hi
          simp only [mem_insert, not_or] at hi
          simp [comb, hx i hi.2, unit, hi.1]
        · intro y hy
          rw [← eq]
          exact hxq _ ⟨s.sub (s.scale hy (p k)) (s.scale hp (y k)), by simp [comb,mul_comm]⟩
      obtain ⟨a,ha,y,hy,hyS⟩ := ih Q q _ lift
      refine ⟨a*p k,mul_pos ha hk,_,s.add hy.1 (s.scale hp (a*z k)),?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [hy.2]; ring
      · rw [hyS i hi]; unfold comb; ring
    · have absent : ∀ y, P y → y k = 0 := by
        intro y hy
        have a : ¬ 0 < y k := fun u => has ⟨y,hy,u⟩
        have b : ¬ 0 < -y k := fun u => has ⟨_,s.neg hy,u⟩
        omega
      have zk : z k = 0 := by
        rw [← point z k]
        apply h
        · intro i hi
          simp only [mem_insert, not_or] at hi
          simp [unit,hi.1]
        · intro y hy; rw [point, absent y hy]
      obtain ⟨a,ha,y,hy,hyS⟩ := ih P s z (fun x hx => h x
        (fun i hi => hx i (fun u => hi (mem_insert_of_mem u))))
      refine ⟨a,ha,y,hy,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [absent y hy,zk,mul_zero]
      · exact hyS i hi

theorem isolate (P : (V → ℤ) → Prop) (s : Stable P)
    (ker : ∀ x, (∀ y, P y → dot y x = 0) → ∀ i, x i = 0) (t : V) :
    ∃ m : ℕ, 0 < m ∧ P (fun i => if i=t then (m:ℤ) else 0) := by
  have h : ∀ x, (∀ i ∉ (univ : Finset V), x i = (0:ℤ)) →
      (∀ y, P y → dot y x = 0) → dot (unit t) x = 0 := by
    intro x _ hx
    simp [dot,ker x hx]
  obtain ⟨a,ha,y,hy,he⟩ := separation univ P s (unit t) h
  refine ⟨a.toNat,by omega,?_⟩
  have e : (fun i => if i=t then (a.toNat:ℤ) else 0) = y := by
    funext i
    rw [he i (mem_univ _), Int.toNat_of_nonneg ha.le]
    simp [unit]
  rw [e]
  exact hy

#print axioms separation
#print axioms isolate
end SupportedSwap.Eliminate
