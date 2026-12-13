module
public import Unclone
public import Eliminate

/-! From integer-column separation and explicit local sign pairings
to a supported bijection at every column. The syntax of signed unions
tracks the exact row switches used: no extra object pairing can enter. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Incidence
open scoped Classical
open Eliminate
variable {V : Type} {A : V → Type} {sg : ∀ v, A v → Bool}

structure Chart (A : V → Type) (sg : ∀ v, A v → Bool) where
  L : V → Bool → Type
  ft : ∀ v b, Fintype (L v b)
  switches : Rows L A sg

namespace Chart
variable (p q : Chart A sg)
def coef (v : V) : ℤ :=
  (@Fintype.card (p.L v true) (p.ft v true) : ℤ) -
    (@Fintype.card (p.L v false) (p.ft v false) : ℤ)

def empty (A : V → Type) (sg : ∀ v, A v → Bool) : Chart A sg where
  L _ _ := Empty
  ft _ _ := inferInstance
  switches := {
    F := id
    ff := fun _ => rfl
    flip := by rintro ⟨v,b,h,a⟩; cases h }

def plus := fun v b => p.L v b ⊕ q.L v b
def cut : Occ (plus p q) A → Occ p.L A ⊕ Occ q.L A
  | ⟨v,b,.inl i,a⟩ => .inl ⟨v,b,i,a⟩
  | ⟨v,b,.inr i,a⟩ => .inr ⟨v,b,i,a⟩
def join : Occ p.L A ⊕ Occ q.L A → Occ (plus p q) A
  | .inl ⟨v,b,i,a⟩ => ⟨v,b,.inl i,a⟩
  | .inr ⟨v,b,i,a⟩ => ⟨v,b,.inr i,a⟩

theorem cut_join (x) : cut p q (join p q x) = x := by
  rcases x with ⟨v,b,i,a⟩ | ⟨v,b,i,a⟩ <;> rfl

theorem join_sign (x) :
    sign (plus p q) A sg (join p q x) =
      Sum.elim (sign p.L A sg) (sign q.L A sg) x := by
  rcases x with ⟨v,b,i,a⟩ | ⟨v,b,i,a⟩ <;> cases b <;> rfl

def add : Chart A sg where
  L := plus p q
  ft v b := by
    letI := p.ft v b; letI := q.ft v b
    unfold plus; infer_instance
  switches := {
    F := fun x => join p q (Sum.map p.switches.F q.switches.F (cut p q x))
    ff := by
      intro x
      rw [cut_join]
      rcases x with ⟨v,b,i | j,a⟩
      · simp only [cut,Sum.map_inl,p.switches.ff]; rfl
      · simp only [cut,Sum.map_inr,q.switches.ff]; rfl
    flip := by
      intro x
      rw [join_sign]
      rcases x with ⟨v,b,i | j,a⟩
      · simp only [cut,Sum.map_inl,Sum.elim_inl,p.switches.flip]
        cases b <;> rfl
      · simp only [cut,Sum.map_inr,Sum.elim_inr,q.switches.flip]
        cases b <;> rfl }

def opp := fun v b => p.L v (!b)
def down : Occ (opp p) A → Occ p.L A
  | ⟨v,b,i,a⟩ => ⟨v,!b,i,a⟩
def up : Occ p.L A → Occ (opp p) A
  | ⟨v,false,i,a⟩ => ⟨v,true,i,a⟩
  | ⟨v,true,i,a⟩ => ⟨v,false,i,a⟩

theorem down_up (x) : down p (up p x) = x := by
  rcases x with ⟨v,b,i,a⟩; cases b <;> rfl
theorem up_down (x) : up p (down p x) = x := by
  rcases x with ⟨v,b,i,a⟩; cases b <;> rfl

theorem up_sign (x) : sign (opp p) A sg (up p x) = !(sign p.L A sg x) := by
  rcases x with ⟨v,b,i,a⟩; cases b <;> simp [up,sign]

def negate : Chart A sg where
  L := opp p
  ft v b := p.ft v (!b)
  switches := {
    F := fun x => up p (p.switches.F (down p x))
    ff := by intro x; rw [down_up,p.switches.ff,up_down]
    flip := by
      intro x
      rw [up_sign,p.switches.flip]
      exact congrArg Bool.not ((up_sign p (down p x)).symm.trans (congrArg _ (up_down p x))) }

theorem coef_empty : (empty A sg).coef = fun _ => 0 := by
  funext v
  exact Int.sub_self ((@Fintype.card Empty inferInstance):ℤ)

private theorem counts (a b c d e f : ℕ) (h : e = a+c) (k : f = b+d) :
    (e:ℤ)-f = (a:ℤ)-b + ((c:ℤ)-d) := by omega

theorem coef_add : (add p q).coef = fun v => p.coef v + q.coef v := by
  funext v
  exact counts _ _ _ _ _ _
    (@Fintype.card_sum _ _ (p.ft v true) (q.ft v true))
    (@Fintype.card_sum _ _ (p.ft v false) (q.ft v false))

theorem coef_negate : p.negate.coef = fun v => -p.coef v := by
  funext v
  exact (Int.neg_sub (@Fintype.card _ (p.ft v true)) (@Fintype.card _ (p.ft v false))).symm

end Chart

inductive Expr (R : Type) : Type
  | zero
  | row (r : R)
  | add (p q : Expr R)
  | neg (p : Expr R)

variable {R : Type} (T : R → Chart A sg)
def eval : Expr R → Chart A sg
  | .zero => Chart.empty A sg
  | .row r => T r
  | .add p q => (eval p).add (eval q)
  | .neg p => (eval p).negate

def made (y : V → ℤ) := ∃ e : Expr R, (eval T e).coef = y
theorem stable : Stable (made T) where
  zero := ⟨.zero,Chart.coef_empty⟩
  add := by
    rintro a b ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨.add p q,Chart.coef_add _ _⟩
  neg := by
    rintro a ⟨p,rfl⟩
    exact ⟨.neg p,Chart.coef_negate _⟩

/-- The equation here is on labels; the object-level equivalence
uses only paths of the assembled switches, followed by a Hall matching. -/
def extracted [Fintype V] [∀ v, Fintype (A v)] (t : V)
    (e : Expr R) (m : ℕ) : Prop :=
  let p := eval T e
  letI : ∀ v b, Fintype (p.L v b) := p.ft
  ∃ h : Balance p.L t m, ∃ b : Fiber A sg t true ≃ Fiber A sg t false,
    ∀ x, ∃ k : Fin m, (clone p.L A sg t m h p.switches (k,x)).2 = b x

private theorem fromDiff (a b c : ℕ) (h : (a:ℤ)-b=c) : a=c+b := by omega

theorem assemble [Fintype V] [∀ v, Fintype (A v)]
    (ker : ∀ x, (∀ r, dot (T r).coef x = 0) → ∀ i, x i = 0) (t : V) :
    ∃ e : Expr R, ∃ m : ℕ, 0 < m ∧ extracted T t e m := by
  have test : ∀ x, (∀ y, made T y → dot y x = 0) → ∀ i, x i = 0 := by
    intro x hx
    exact ker x (fun r => hx _ ⟨.row r,rfl⟩)
  obtain ⟨m,hm,e,he⟩ := isolate (made T) (stable T) test t
  let p := eval T e
  let inst : ∀ v b, Fintype (p.L v b) := p.ft
  have h : Balance p.L t m := by
    intro v
    have h' := congrFun he v
    change (Fintype.card (p.L v true) : ℤ) - Fintype.card (p.L v false) =
      (if v=t then (m:ℤ) else 0) at h'
    by_cases e : v=t
    · rw [if_pos e] at h' ⊢
      exact fromDiff _ _ m h'
    · rw [if_neg e] at h' ⊢
      exact fromDiff _ _ 0 h'
  exact ⟨e,m,hm,h,actual p.L A sg t hm h p.switches⟩

#print axioms Chart.add
#print axioms Chart.negate
#print axioms stable
#print axioms assemble
end SupportedSwap.Incidence
