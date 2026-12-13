module
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Equiv.Basic

/-! An elementary switch for supported permutations and a general constructive
description of signed path splicing. No hypothesis compares fiber cardinalities.
This module does not include the Jucys--Murphy linear certificate argument. -/
@[expose] public section
namespace SupportedSwap
universe u
variable {α : Type u}

section Delete
variable [DecidableEq α]

/-- Remove the indicated letter from its cycle, fixing it as an ambient point. -/
def eraseAt (w : α ≃ α) (x : α) : α ≃ α :=
  w.trans (Equiv.swap x (w x))

theorem erase_fixed (w : α ≃ α) (x : α) : eraseAt w x x = x := by
  simp [eraseAt]

theorem put_back (w : α ≃ α) (x y : α) :
    Equiv.swap x (w x) (eraseAt w x y) = w y := by
  simp [eraseAt]

def Covers (w : α ≃ α) (D : α → Prop) : Prop := ∀ x, ¬D x → w x = x

theorem erase_covers {w : α ≃ α} {D : α → Prop} (h : Covers w D) (i : α) :
    Covers (eraseAt w i) (fun x => D x ∧ x ≠ i) := by
  intro x hx
  by_cases eq : x = i
  · subst x; exact erase_fixed w i
  have out : ¬ D x := fun hD => hx ⟨hD, eq⟩
  have fix := h x out
  have ne : x ≠ w i := by
    intro e; exact eq (w.injective (fix.trans e))
  simp only [eraseAt, Equiv.trans_apply, fix, Equiv.swap_apply_of_ne_of_ne eq ne]

/-- The two deletions in the mixed-membership case are conjugate. -/
theorem erase_conjugate (w : α ≃ α) (i x : α) :
    Equiv.swap i (w.symm i) (eraseAt w i (Equiv.swap i (w.symm i) x)) =
      eraseAt w (w.symm i) x := by
  have move := (w.injective.swap_apply i (w.symm i) x).symm
  rw [w.apply_symm_apply, Equiv.swap_comm (w i) i] at move
  simp only [eraseAt, Equiv.trans_apply, w.apply_symm_apply, move,
    Equiv.swap_apply_self]
  rw [Equiv.swap_comm]

/-- Conjugacy also transports the entire declared support, not just moved points. -/
theorem erase_marks {w : α ≃ α} {D : α → Prop} (h : Covers w D)
    {i : α} (hn : w i ≠ i) (x : α) :
    let b := w.symm i
    (D x ∧ x ≠ i) ↔ (D (Equiv.swap i b x) ∧ Equiv.swap i b x ≠ b) := by
  have di : D i := by by_contra hh; exact hn (h i hh)
  have nb : w.symm i ≠ i := by
    intro eq; exact hn ((congrArg w eq).symm.trans (w.apply_symm_apply i))
  have db : D (w.symm i) := by
    by_contra hh
    exact nb ((h _ hh).symm.trans (w.apply_symm_apply i))
  dsimp only
  by_cases hi : x = i
  · subst x; simp
  by_cases hb : x = w.symm i
  · subst x; simp [di, db, nb, Ne.symm nb]
  simp [Equiv.swap_apply_of_ne_of_ne hi hb, hi, hb]
end Delete

structure Wiring (α : Type u) where
  F : α → α
  G : α → α
  sign : α → Bool
  ff : ∀ x, F (F x) = x
  gg : ∀ x, G (G x) = x
  flipF : ∀ x, sign (F x) = !(sign x)
  flipG : ∀ x, G x ≠ x → sign (G x) = !(sign x)

namespace Wiring
variable (a : Wiring α)
def boundary (x : α) : Prop := a.G x = x
def step (x : α) := a.G (a.F x)
def walk (x : α) : ℕ → α
  | 0 => x
  | k+1 => a.step (walk x k)

theorem walk_shift (x : α) (k : ℕ) : a.walk (a.step x) k = a.walk x (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg a.step ih

theorem step_injective : Function.Injective a.step := by
  intro x y h
  have H := congrArg a.F (congrArg a.G h)
  simpa only [step, a.gg, a.ff] using H

/-- A finite injective trajectory returns to its starting vertex. -/
theorem returns [Finite α] (x : α) : ∃ k, a.step (a.walk x k) = x := by
  obtain ⟨m,n,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (a.walk x)
  have down : ∀ i j : ℕ, i < j → a.walk x i = a.walk x j →
      ∃ k, a.step (a.walk x k) = x := by
    intro i; induction i with
    | zero =>
      intro j hj h; cases j with
      | zero => omega
      | succ j => exact ⟨j, h.symm⟩
    | succ i ih =>
      intro j hj h; cases j with
      | zero => omega
      | succ j => exact ih j (by omega) (a.step_injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact down m n h he
  · exact down n m h he.symm

/-- Travel along F, then G if not at a boundary; stop at the first exposed vertex. -/
inductive Exit : α → α → Prop
  | stop (x) (endpt : a.boundary (a.F x)) : Exit x (a.F x)
  | more (x) {y} (inside : ¬ a.boundary (a.F x))
      (rest : Exit (a.step x) y) : Exit x y

theorem eventually (k : ℕ) (x : α) (ok : a.boundary (a.F (a.walk x k))) :
    ∃ y, a.Exit x y := by
  induction k generalizing x with
  | zero => exact ⟨_, .stop x ok⟩
  | succ k ih =>
    by_cases stop : a.boundary (a.F x)
    · exact ⟨_, .stop x stop⟩
    · rw [← a.walk_shift x k] at ok
      obtain ⟨y, hy⟩ := ih (a.step x) ok
      exact ⟨y, .more x stop hy⟩

theorem exists_exit [Finite α] (x : α) (h : a.boundary x) : ∃ y, a.Exit x y := by
  obtain ⟨k,hk⟩ := a.returns x
  have last : a.F (a.walk x k) = x := by
    have eq := congrArg a.G hk
    simpa only [step, a.gg] using eq.trans h
  apply a.eventually k x; rw [last]; exact h

theorem unique {x y z : α} (p : a.Exit x y) (q : a.Exit x z) : y = z := by
  induction p with
  | stop x e =>
    cases q with
    | stop => rfl
    | more _ h _ => exact False.elim (h e)
  | more x h _ ih =>
    cases q with
    | stop _ e => exact False.elim (h e)
    | more _ _ rest => exact ih rest

theorem opposite {x y : α} (p : a.Exit x y) :
    a.boundary y ∧ a.sign y = !(a.sign x) := by
  induction p with
  | stop x e => exact ⟨e,a.flipF x⟩
  | more x h _ ih =>
    refine ⟨ih.1, ?_⟩
    rw [ih.2]; simp only [step, a.flipG (a.F x) h, a.flipF, Bool.not_not]

theorem backward {x y z : α} (p : a.Exit x y)
    (back : ∀ t, a.F t = x → a.Exit t z) : a.Exit y z := by
  induction p with
  | stop x _ => exact back _ (a.ff x)
  | more x h _ ih =>
    apply ih
    intro t ht
    have eq : a.step t = a.F x := by rw [step, ht, step, a.gg]
    have in' : ¬ a.boundary (a.F t) := by
      intro b; apply h
      exact ht.symm.trans ((show a.step t = a.F t from b).symm.trans eq)
    apply Exit.more t in'
    rw [eq]
    exact back _ (a.ff x)

theorem reverse {x y : α} (p : a.Exit x y) (hx : a.boundary x) : a.Exit y x := by
  apply a.backward p
  intro t ht
  have h : a.boundary (a.F t) := by rw [ht]; exact hx
  exact ht ▸ (Exit.stop t h : a.Exit t (a.F t))

/-- The endpoint is characterized by a deterministic finite path, not by ranking sets. -/
noncomputable def splice [Finite α] (x : {x // a.boundary x}) : {x // a.boundary x} :=
  let h := a.exists_exit x.val x.property
  ⟨h.choose, (a.opposite h.choose_spec).1⟩

theorem splice_path [Finite α] (x : {x // a.boundary x}) : a.Exit x.val (a.splice x).val :=
  (a.exists_exit x.val x.property).choose_spec

theorem splice_involutive [Finite α] : Function.Involutive a.splice := by
  intro x; apply Subtype.ext
  exact a.unique (a.splice_path (a.splice x)) (a.reverse (a.splice_path x) x.property)

theorem splice_opposite [Finite α] (x : {x // a.boundary x}) :
    a.sign (a.splice x).val = !(a.sign x.val) :=
  (a.opposite (a.splice_path x)).2

noncomputable def signedEquiv [Finite α] :
    {x : {z // a.boundary z} // a.sign x.val = true} ≃
    {x : {z // a.boundary z} // a.sign x.val = false} where
  toFun x := ⟨a.splice x.val, by rw [a.splice_opposite, x.property]; rfl⟩
  invFun y := ⟨a.splice y.val, by rw [a.splice_opposite, y.property]; rfl⟩
  left_inv x := Subtype.ext (a.splice_involutive x.val)
  right_inv y := Subtype.ext (a.splice_involutive y.val)
end Wiring
#print axioms erase_covers
#print axioms erase_conjugate
#print axioms erase_marks
#print axioms Wiring.returns
#print axioms Wiring.exists_exit
#print axioms Wiring.unique
#print axioms Wiring.reverse
#print axioms Wiring.splice_involutive
#print axioms Wiring.splice_opposite
#print axioms Wiring.signedEquiv
end SupportedSwap
