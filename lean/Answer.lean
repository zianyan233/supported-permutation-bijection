module
public import Placement

/-! Combination of all rows and specialization to the prescribed
intersection Z and full union. The proof gives equivalences rather
than a cardinality identity. -/
@[expose] public section
noncomputable section
namespace SupportedSwap
open scoped Classical
namespace Pair
variable {X Y : Type} {s : X → Bool} {t : Y → Bool}

def opposite (e : X ≃ Y) (h : ∀ x, t (e x) = !(s x)) :
    Pair (Sum.elim s t) where
  act := Sum.elim (fun x => .inr (e x)) (fun y => .inl (e.symm y))
  square := by rintro (x | y) <;> simp
  flip := by
    rintro (x | y)
    · exact h x
    · have a := h (e.symm y)
      rw [e.apply_symm_apply] at a
      change s (e.symm y) = !t y
      rw [a,Bool.not_not]

def vacant {X : Type} (s : X → Bool) (h : ∀ _ : X, False) : Pair s :=
  ⟨id,fun _ => rfl,fun x => False.elim (h x)⟩
end Pair
namespace Mark
open Equiv Finset Incidence
variable {n : ℕ}

namespace Mirror
variable (a b : Kind) (d : ℕ) (h : P (n+1))

abbrev Source := objects a b d h ⊕ objects a b d h⁻¹
abbrev Target := Occ (Matrix.mirror h).L (objects a b d)
def label (g : P (n+1)) (s : Bool) (hg : (if s then h else h⁻¹) = g) :
    (Matrix.mirror h).L g true :=
  show ↥(({true,false} : Finset Bool).filter fun k => (if k then h else h⁻¹) = g) from
    ⟨s,mem_filter.mpr ⟨by cases s <;> simp,hg⟩⟩

def push : Source a b d h → Target a b d h
  | .inl o => ⟨h,true,label h h true rfl,o⟩
  | .inr o => ⟨h⁻¹,true,label h h⁻¹ false rfl,o⟩

def raw (z : Target a b d h) : Raw (n+1) := z.2.2.2.val
def badge (z : Target a b d h) : Bool := by
  rcases z with ⟨g,s,k,o⟩
  exact k.val

theorem inj : Function.Injective (push a b d h) := by
  rintro (x|y) (x'|y') e
  · exact congrArg Sum.inl (Subtype.ext (congrArg (raw a b d h) e))
  · exact False.elim ((show true ≠ false from by decide) (congrArg (badge a b d h) e))
  · exact False.elim ((show true ≠ false from by decide) (congrArg (badge a b d h) e.symm))
  · exact congrArg Sum.inr (Subtype.ext (congrArg (raw a b d h) e))

theorem surj : Function.Surjective (push a b d h) := by
  rintro ⟨g,s,k,o⟩
  cases s
  · have nil : k.val ∈ (∅ : Finset Bool) := (mem_filter.mp k.property).1
    exact False.elim (notMem_empty _ nil)
  · have eq : (if k.val then h else h⁻¹) = g := (mem_filter.mp k.property).2
    cases e : k.val
    · rw [e] at eq
      change h⁻¹ = g at eq
      subst g
      have hk : k = label h h⁻¹ false rfl := Subtype.ext e
      rw [hk]
      exact ⟨.inr o,rfl⟩
    · rw [e] at eq
      change h = g at eq
      subst g
      have hk : k = label h h true rfl := Subtype.ext e
      rw [hk]
      exact ⟨.inl o,rfl⟩

def mirrorSwitch : Pair (sign (Matrix.mirror h).L (objects a b d) (tag a b d)) := by
  let e := Equiv.ofBijective (push a b d h) ⟨inj a b d h,surj a b d h⟩
  let r : Pair (Sum.elim (tag a b d h) (tag a b d h⁻¹)) :=
    Pair.opposite (inversion a b d h) (fun _ => rfl)
  apply Pair.carry r e.symm
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [e.symm_apply_apply]
  cases x <;> rfl

def plate : Plate (objects a b) (tag a b) (Matrix.mirror h) d where
  I := Empty
  fi := inferInstance
  E := Empty
  fe := inferInstance
  idx x := nomatch x
  next x := nomatch x
  drop x := nomatch x
  pos x := nomatch x
  localSwap := (mirrorSwitch a b d h).together (Pair.vacant _ (by
    rintro (⟨e,_⟩ | ⟨e,_⟩) <;> cases e))
end Mirror

def allPlates (a b : Kind) (d : ℕ) (r : Matrix.Test n) :
    Plate (objects a b) (tag a b) (Matrix.matrix r) d :=
  match r with
  | .inl (i,h) => Star.plate a b i d h
  | .inr h => Mirror.plate a b d h

theorem graded (a b : Kind) (d : ℕ) (g : P (n+1)) :
    Nonempty ({o : objects a b d g // tag a b d g o = true} ≃
      {o : objects a b d g // tag a b d g o = false}) :=
  Matrix.fromRows (objects a b) (tag a b) d (fun j _ r => allPlates a b j r) d (le_refl _) g

def reciprocal (g : P n) (hg : g⁻¹=g) (Z : Finset (I n)) (a b : Kind) :
    Fac g Z a b → Fac g Z b a :=
  fun o => ⟨(rev o.val.2,rev o.val.1),by
    obtain ⟨v,w,t,p,u,m⟩ := o.property
    refine ⟨rev_ok w,rev_ok v,?_,?_,?_,?_⟩
    · simpa using congrArg Prod.swap t
    · have eq := (congrArg Inv.inv p).trans hg
      simpa only [rev,mul_inv_rev] using eq
    · exact (union_comm _ _).trans u
    · exact (inter_comm _ _).trans m⟩

/-- For every finite alphabet, target, prescribed overlap and both
declared cycle types, the two orders have an explicit bijection family.
No equality of their cardinalities is assumed. -/
theorem answer (g : P n) (Z : Finset (I n)) (a b : Kind) :
    Nonempty (Fac g Z a b ≃ Fac g Z b a) := by
  cases n with
  | zero =>
    have hg : g⁻¹ = g := Equiv.ext fun i => Fin.elim0 i
    refine ⟨⟨reciprocal g hg Z a b,reciprocal g hg Z b a,?_,?_⟩⟩
    · intro o; apply Subtype.ext
      change (rev (rev o.val.1),rev (rev o.val.2)) = o.val
      simp
    · intro o; apply Subtype.ext
      change (rev (rev o.val.1),rev (rev o.val.2)) = o.val
      simp
  | succ n =>
    obtain ⟨f⟩ := graded a b (degree Z) g
    exact ⟨(specialize g Z a b true).trans (f.trans (specialize g Z a b false).symm)⟩

/-- Use cycle partitions with declared one-cycles as in Problem 5.24.
An impossible kind, including one not realizable on this alphabet,
does not have to be filtered out before applying the theorem. -/
def ofPartition (parts : Multiset ℕ) : Kind :=
  (parts.sum,parts.filter (fun t => t ≠ 1))

theorem problem524 (g : P n) (Z : Finset (I n)) (lam mu : Multiset ℕ) :
    Nonempty (Fac g Z (ofPartition lam) (ofPartition mu) ≃
      Fac g Z (ofPartition mu) (ofPartition lam)) :=
  answer g Z _ _

#print axioms problem524
#print axioms Mirror.plate
#print axioms allPlates
#print axioms graded
#print axioms answer
end Mark
end SupportedSwap
