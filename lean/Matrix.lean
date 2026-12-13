module
public import Permute
public import Descend

/-! The full label matrix. There is one column per permutation. Before
row elimination retain both columns g and g⁻¹ and adjoin the inversion
rows. Identifying them up to sign first is an optional compression. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Matrix
open Equiv Finset _root_.SupportedSwap.Symmetric Incidence Eliminate
open scoped Classical

variable {V T : Type} [DecidableEq V]
def ports (s : Bool → Finset T) (f : Bool → T → V) : Ports V where
  L g b := ↥((s b).filter fun t => f b t = g)
  ft _ _ := inferInstance

theorem value [Fintype V] (s : Bool → Finset T) (f : Bool → T → V) (x : V → ℤ) :
    dot (weight (ports s f)) x =
      (∑ t ∈ s true, x (f true t)) - (∑ t ∈ s false, x (f false t)) := by
  have c (g b) : @Fintype.card _ ((ports s f).ft g b) =
      ((s b).filter fun t => f b t = g).card :=
    Fintype.card_coe ((s b).filter fun t => f b t = g)
  simp only [dot,weight,c,sub_mul,sum_sub_distrib]
  have e (b) : (∑ g, (((s b).filter fun t => f b t = g).card : ℤ)*x g) =
      ∑ t ∈ s b, x (f b t) := by
    simpa only [sum_const,nsmul_eq_mul] using sum_fiberwise' (s b) (f b) x
  rw [e,e]

variable {n : ℕ}
def star (i : Point n) (h : G n) : Ports (G n) :=
  ports (fun _ => Iio i) (fun b j => if b then swap i j * h else h * swap i j)

def mirror (h : G n) : Ports (G n) :=
  ports (fun b => if b then ({true,false} : Finset Bool) else ∅)
    (fun _ k => if k then h else h⁻¹)

theorem star_eval (i : Point n) (h : G n) (x : G n → ℤ) :
    dot (weight (star i h)) x = L i x h - R i x h := by
  unfold star; rw [value]; rfl

theorem mirror_eval (h : G n) (x : G n → ℤ) :
    dot (weight (mirror h)) x = x h + x h⁻¹ := by
  unfold mirror; rw [value]; simp

abbrev Test (n : ℕ) := (Point n × G n) ⊕ G n
def matrix : Test n → Ports (G n)
  | .inl (i,h) => star i h
  | .inr h => mirror h

theorem kernel (x : G n → ℤ) (h : ∀ r, dot (weight (matrix r)) x = 0) :
    ∀ g, x g = 0 := by
  apply starRank x
  · intro g
    have e := h (.inr g)
    change dot (weight (mirror g)) x = 0 at e
    rw [mirror_eval] at e
    omega
  · intro i g
    have e := h (.inl (i,g))
    change dot (weight (star i g)) x = 0 at e
    rw [star_eval] at e
    exact (sub_eq_zero.mp e).symm

theorem fromRows (A : ℕ → G n → Type) (sg : ∀ d v, A d v → Bool)
    [∀ d v, Fintype (A d v)] (D : ℕ)
    (B : ∀ d ≤ D, ∀ r, Plate A sg (matrix r) d) :
    ∀ d ≤ D, Success A sg d :=
  descend matrix kernel D B

#print axioms value
#print axioms star_eval
#print axioms mirror_eval
#print axioms kernel
#print axioms fromRows
end SupportedSwap.Matrix
