module
public import SwitchPath
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

/-! Splicing the signed row occurrences down to copies of one column.
The numerical balance assumption concerns labels only, never the objects.
One copy of every object occupies each port of its own column. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Incidence
open scoped Classical
variable {V : Type} (L : V → Bool → Type) (A : V → Type)
  (sg : ∀ v, A v → Bool) (t : V) (m : ℕ)

abbrev Occ := Σ v, Σ b, L v b × A v

def sign : Occ L A → Bool
  | ⟨v, true, _, a⟩ => sg v a
  | ⟨v, false, _, a⟩ => !(sg v a)

structure Rows where
  F : Occ L A → Occ L A
  ff : ∀ x, F (F x) = x
  flip : ∀ x, sign L A sg (F x) = !(sign L A sg x)

/-- All the negative labels are cancelled. The sole surplus, in
column t, consists of m positive labels. No cardinalities of A appear. -/
def Balance [∀ v b, Fintype (L v b)] : Prop :=
  ∀ v, Fintype.card (L v true) =
    (if v=t then m else 0) + Fintype.card (L v false)

abbrev Leftover (v : V) := { _k : Fin m // v=t }
abbrev Assignment := ∀ v, L v true ≃ Leftover t m v ⊕ L v false

def assign [∀ v b, Fintype (L v b)] (h : Balance L t m) :
    Assignment L t m := by
  intro v
  apply Fintype.equivOfCardEq
  rw [h v,Fintype.card_sum]
  by_cases e : v=t <;> simp [Leftover,e]

abbrev Interior := Σ v, L v false × A v
abbrev Wire := (Fin m × A t) ⊕ (Interior L A × Bool)

variable (c : Assignment L t m)

def pack : Wire L A t m → Occ L A
  | .inl (k,a) => ⟨t,true,(c t).symm (.inl ⟨k,rfl⟩),a⟩
  | .inr (⟨v,l,a⟩,false) => ⟨v,false,l,a⟩
  | .inr (⟨v,l,a⟩,true) => ⟨v,true,(c v).symm (.inr l),a⟩

def unpack : Occ L A → Wire L A t m
  | ⟨v,false,l,a⟩ => .inr (⟨v,l,a⟩,false)
  | ⟨v,true,l,a⟩ =>
    match c v l with
    | .inl k => .inl (k.val,k.property ▸ a)
    | .inr j => .inr (⟨v,j,a⟩,true)

theorem pack_unpack (x : Occ L A) :
    pack L A t m c (unpack L A t m c x) = x := by
  rcases x with ⟨v, b, l, a⟩
  cases b
  · rfl
  · obtain ⟨k | j, rfl⟩ := (c v).symm.surjective l
    · rcases k with ⟨k,h⟩
      subst v
      simp [unpack,pack]
    · simp [unpack,pack]

theorem unpack_pack (x : Wire L A t m) :
    unpack L A t m c (pack L A t m c x) = x := by
  rcases x with ⟨k,a⟩ | ⟨⟨v,l,a⟩, b⟩
  · simp [unpack,pack]
  · cases b <;> simp [unpack,pack]

def flipWire : Wire L A t m → Wire L A t m
  | .inl z => .inl z
  | .inr (z,b) => .inr (z,!b)

variable (r : Rows L A sg)

def wiring : Wiring (Wire L A t m) where
  F x := unpack L A t m c (r.F (pack L A t m c x))
  G := flipWire L A t m
  sign x := sign L A sg (pack L A t m c x)
  ff x := by rw [pack_unpack, r.ff, unpack_pack]
  gg x := by
    rcases x with z | ⟨z,b⟩
    · rfl
    · cases b <;> rfl
  flipF x := by rw [pack_unpack, r.flip]
  flipG x h := by
    rcases x with z | ⟨⟨v,l,a⟩,b⟩
    · exact False.elim (h rfl)
    · cases b <;> simp [flipWire,sign,pack]

abbrev Fiber (b : Bool) := { a : A t // sg t a = b }

def expose (b : Bool) :
    (Fin m × Fiber A sg t b) ≃
    {x : {z // (wiring L A sg t m c r).boundary z} //
       (wiring L A sg t m c r).sign x.val = b} := by
  let send : (Fin m × Fiber A sg t b) →
      {x : {z // (wiring L A sg t m c r).boundary z} //
       (wiring L A sg t m c r).sign x.val = b} :=
    fun p => ⟨⟨.inl (p.1,p.2.val),rfl⟩,p.2.property⟩
  apply Equiv.ofBijective send
  constructor
  · rintro ⟨k,a,ha⟩ ⟨l,d,hd⟩ he
    have h : (k,a) = (l,d) := Sum.inl.inj (congrArg (fun x => x.val.val) he)
    exact Prod.ext (congrArg (fun z : Fin m × A t => z.1) h) (Subtype.ext (congrArg Prod.snd h))
  · rintro ⟨⟨⟨k,a⟩ | ⟨z,d⟩,h⟩,hb⟩
    · exact ⟨(k,⟨a,hb⟩),rfl⟩
    · cases d <;> simp [Wiring.boundary,wiring,flipWire] at h

/-- From the row switches and the signed label count, produce (3). -/
def clone [Fintype V] [∀ v b, Fintype (L v b)] [∀ v, Fintype (A v)]
    (h : Balance L t m) (r : Rows L A sg) :
    (Fin m × Fiber A sg t true) ≃ (Fin m × Fiber A sg t false) :=
  let d := assign L t m h
  (expose L A sg t m d r true).trans
    ((wiring L A sg t m d r).signedEquiv.trans (expose L A sg t m d r false).symm)

#print axioms assign
#print axioms pack_unpack
#print axioms unpack_pack
#print axioms wiring
#print axioms expose
#print axioms clone
end SupportedSwap.Incidence
