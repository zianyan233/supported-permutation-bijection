module
public import Incidence
public import Mathlib.Combinatorics.Hall.Finite

/-! Remove the copy labels using only edges of the clone map.
No equality of object counts is an input. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Incidence
open Finset
open scoped Classical

variable {X Y : Type} {m : ℕ} (e : Fin m × X ≃ Fin m × Y)

def links (x : X) : Finset Y := univ.image (fun k => (e (k,x)).2)

theorem hall (hm : 0 < m) (s : Finset X) :
    s.card ≤ (s.biUnion (links e)).card := by
  let back := s.biUnion (links e)
  let f : Fin m × ↥s → Fin m × ↥back := fun p =>
    ((e (p.1,p.2.val)).1,
      ⟨(e (p.1,p.2.val)).2, mem_biUnion.mpr
        ⟨p.2.val, p.2.property, mem_image.mpr ⟨p.1, mem_univ _, rfl⟩⟩⟩)
  have inj : Function.Injective f := by
    intro p q h
    have he : e (p.1,p.2.val) = e (q.1,q.2.val) :=
      Prod.ext (congrArg (fun z : Fin m × ↥back => z.1) h) (congrArg (fun x => x.2.val) h)
    have he' := e.injective he
    exact Prod.ext (congrArg (fun z : Fin m × X => z.1) he') (Subtype.ext (congrArg Prod.snd he'))
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    Fintype.card_coe] at h
  exact Nat.le_of_mul_le_mul_left h hm

theorem divide [Fintype X] [Fintype Y] (hm : 0 < m) :
    ∃ b : X ≃ Y, ∀ x, ∃ k : Fin m, (e (k,x)).2 = b x := by
  obtain ⟨f,hf,he⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (links e)).mp (hall e hm)
  have h := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at h
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, Nat.eq_of_mul_eq_mul_left hm h⟩
  refine ⟨Equiv.ofBijective f hb, ?_⟩
  intro x
  obtain ⟨i,_,hi⟩ := mem_image.mp (he x)
  exact ⟨i,hi⟩

theorem actual {V : Type} (L : V → Bool → Type) (A : V → Type)
    (sg : ∀ v, A v → Bool) (t : V)
    [Fintype V] [∀ v b, Fintype (L v b)] [∀ v, Fintype (A v)]
    (hm : 0 < m) (h : Balance L t m) (r : Rows L A sg) :
    ∃ b : Fiber A sg t true ≃ Fiber A sg t false,
      ∀ x, ∃ k : Fin m, (clone L A sg t m h r (k,x)).2 = b x :=
  divide (clone L A sg t m h r) hm

#print axioms hall
#print axioms divide
#print axioms actual
end SupportedSwap.Incidence
