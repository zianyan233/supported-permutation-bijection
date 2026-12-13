module
public import Assemble

/-! A graded elimination principle. A level consists of object sets
indexed by matrix columns. For each row, local switches are allowed
to leave the leading terms for terms of smaller defect or for terms
with an immediate independent pairing. Alternating paths remove both.
No pairings of the desired fibers, or counts comparing the two signs,
are inputs. For the permutation application the defect is 3^n - 1 - q. -/
@[expose] public section
noncomputable section
namespace SupportedSwap
open scoped Classical
structure Pair {X : Type} (s : X → Bool) where
  act : X → X
  square : ∀ x, act (act x) = x
  flip : ∀ x, s (act x) = !(s x)

namespace Pair
variable {X Y : Type} {s : X → Bool} {t : Y → Bool}

def together (p : Pair s) (q : Pair t) : Pair (Sum.elim s t) where
  act := Sum.map p.act q.act
  square := by
    rintro (x | y)
    · exact congrArg Sum.inl (p.square x)
    · exact congrArg Sum.inr (q.square y)
  flip := by
    rintro (x | y)
    · exact p.flip x
    · exact q.flip y

def fromEquiv (e : {x // s x = true} ≃ {x // s x = false}) : Pair s where
  act x := if h : s x = true then (e ⟨x,h⟩).val else
    (e.symm ⟨x, by cases sx : s x <;> simp_all⟩).val
  square x := by
    by_cases h : s x = true
    · let y := e ⟨x,h⟩
      have hy := y.property
      rw [dif_pos h]
      change (if k : s y.val = true then (e ⟨y.val,k⟩).val else _) = x
      rw [dif_neg (by simp [hy])]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x,h⟩)
    · have hf : s x = false := by cases sx : s x <;> simp_all
      let y := e.symm ⟨x,hf⟩
      rw [dif_neg h]
      change (if k : s y.val = true then (e ⟨y.val,k⟩).val else _) = x
      rw [dif_pos y.property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hf⟩)
  flip x := by
    by_cases h : s x = true
    · rw [dif_pos h,h]
      exact (e ⟨x,h⟩).property
    · have hf : s x = false := by cases sx : s x <;> simp_all
      rw [dif_neg h,hf]
      exact (e.symm ⟨x,hf⟩).property

def wires (all : Pair (Sum.elim s t)) (tail : Pair t) : Wiring (X ⊕ Y) where
  F := all.act
  G := Sum.map id tail.act
  sign := Sum.elim s t
  ff := all.square
  gg := by
    rintro (x | y)
    · rfl
    · exact congrArg Sum.inr (tail.square y)
  flipF := all.flip
  flipG := by
    rintro (x | y) h
    · exact False.elim (h rfl)
    · exact tail.flip y

def boundary (all : Pair (Sum.elim s t)) (tail : Pair t) :
    X ≃ {z // (wires all tail).boundary z} := by
  apply Equiv.ofBijective (fun x => ⟨.inl x,rfl⟩)
  constructor
  · intro x y h
    exact Sum.inl.inj (congrArg Subtype.val h)
  · rintro ⟨x | y,h⟩
    · exact ⟨x,rfl⟩
    · have eq : tail.act y = y := Sum.inr.inj h
      have ht := tail.flip y
      rw [eq] at ht
      cases u : t y <;> simp [u] at ht

def trim [Fintype X] [Fintype Y] (all : Pair (Sum.elim s t)) (tail : Pair t) : Pair s where
  act x := (boundary all tail).symm ((wires all tail).splice (boundary all tail x))
  square x := by
    rw [Equiv.apply_symm_apply, (wires all tail).splice_involutive,Equiv.symm_apply_apply]
  flip x := by
    let w := wires all tail
    let e := boundary all tail
    have se (z) : s (e.symm z) = w.sign z.val := by
      rw [← e.apply_symm_apply z]
      rw [e.symm_apply_apply]
      rfl
    exact (se _).trans (w.splice_opposite (e x))

end Pair
end SupportedSwap

namespace SupportedSwap.Incidence
open scoped Classical
open Eliminate
variable {V R : Type}

structure Ports (V : Type) where
  L : V → Bool → Type
  ft : ∀ v b, Fintype (L v b)
def weight (p : Ports V) (v : V) : ℤ :=
  (@Fintype.card (p.L v true) (p.ft v true) : ℤ) -
    (@Fintype.card (p.L v false) (p.ft v false) : ℤ)

variable (A : ℕ → V → Type) (sg : ∀ d v, A d v → Bool)
def Success (d : ℕ) : Prop :=
  ∀ v, Nonempty (Fiber (A d) (sg d) v true ≃ Fiber (A d) (sg d) v false)

/-- The exposed signs are signed occurrences in one given row.
Immediate pairs include the two middle terms and inversion on self-inverse products.
The remaining ports carry precisely the objects of smaller-defect columns. -/
structure Plate (p : Ports V) (d : ℕ) where
  I : Type
  fi : Fintype I
  E : Type
  fe : Fintype E
  idx : E → V
  next : E → ℕ
  drop : ∀ k, next k < d
  pos : E → Bool
  localSwap :
    Pair (Sum.elim (sign p.L (A d) (sg d))
      (Sum.elim (fun z : I × Bool => z.2)
      (fun z : Σ k : E, A (next k) (idx k) =>
        if pos z.1 then sg (next z.1) (idx z.1) z.2 else !(sg (next z.1) (idx z.1) z.2))))

def instant (I : Type) : Pair (fun z : I × Bool => z.2) where
  act p := (p.1,!p.2)
  square := by rintro ⟨i,b⟩; cases b <;> rfl
  flip := fun _ => rfl

variable {A sg}
def recovery {p : Ports V} {d : ℕ} (B : Plate A sg p d)
    (ih : ∀ i < d, Success A sg i) :
    Pair (fun z : Σ k : B.E, A (B.next k) (B.idx k) =>
      if B.pos z.1 then sg (B.next z.1) (B.idx z.1) z.2 else
        !(sg (B.next z.1) (B.idx z.1) z.2)) := by
  let U (k : B.E) : Pair (sg (B.next k) (B.idx k)) :=
    Pair.fromEquiv (Classical.choice (ih _ (B.drop k) (B.idx k)))
  refine ⟨fun z => ⟨z.1,(U z.1).act z.2⟩,?_,?_⟩
  · rintro ⟨k,a⟩
    exact congrArg (Sigma.mk k) ((U k).square a)
  · rintro ⟨k,a⟩
    dsimp only
    rw [(U k).flip]
    cases B.pos k <;> rfl

def view [Fintype V] [∀ d v, Fintype (A d v)]
    {p : Ports V} {d : ℕ} (B : Plate A sg p d)
    (ih : ∀ i < d, Success A sg i) : Chart (A d) (sg d) := by
  letI := B.fi
  letI := B.fe
  letI : ∀ v b, Fintype (p.L v b) := p.ft
  let pairing := B.localSwap.trim ((instant B.I).together (recovery B ih))
  exact ⟨p.L,p.ft,⟨pairing.act,pairing.square,pairing.flip⟩⟩

/-- 
The inputs are (i) an integer kernel test on the label matrix only and
(ii) one local switch for each row and degree, including its lower terms.
The conclusion gives actual equivalences of the positive and negative fibers.
-/
theorem descend [Fintype V] [∀ d v, Fintype (A d v)]
    (ports : R → Ports V)
    (ker : ∀ x, (∀ r, dot (weight (ports r)) x = 0) → ∀ i, x i = 0)
    (D : ℕ) (B : ∀ d ≤ D, ∀ r, Plate A sg (ports r) d) :
    ∀ d ≤ D, Success A sg d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd t
    let T (r) := view (B d hd r) (fun i hi => ih i hi (le_trans hi.le hd))
    obtain ⟨e,m,_,out⟩ := assemble T ker t
    obtain ⟨_,f,_⟩ := out
    exact ⟨f⟩

#print axioms Pair.trim
#print axioms recovery
#print axioms descend
end SupportedSwap.Incidence
