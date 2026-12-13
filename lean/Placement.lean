module
public import Matrix
public import Edges

/-! Identify the exposed before/after terms with all occurrence labels,
plus the terms at strictly smaller defect. The maps are on individual
objects and the witnesses of bijectivity below make no use of counts. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Mark
open Equiv Finset Incidence
open scoped Classical
variable {n : ℕ}

structure Slot (n : ℕ) where
  right : Bool
  j : I n
  flags : Finset (I n)

namespace Slot
instance : Fintype (Slot n) :=
  Fintype.ofInjective (fun c => (c.right,c.j,c.flags)) (by
    rintro ⟨r,j,f⟩ ⟨r',j',f'⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl)

def point (i : I n) (h : P n) (c : Slot n) : P n :=
  if c.right then h * swap i c.j else swap i c.j * h
def score (i : I n) (c : Slot n) : ℕ := loss i c.flags
def pos (i : I n) (c : Slot n) : Bool := !(neg c.right c.flags ^^ odd (peak i))
def allowed (i : I n) (c : Slot n) := i ≠ c.j ∧ i ∉ c.flags ∧ c.j ∉ c.flags
def put (c : Slot n) (o : Raw n) : Term n := ⟨c.right,c.right,c.j,c.flags,o⟩
def read (u : Term n) : Slot n := ⟨u.right,u.j,u.flags⟩

theorem fixed (c : Slot n) (i : I n) (h : P n) (o : Raw n) :
    (c.put o).side i = h ↔ prod o = c.point i h := by
  rcases c with ⟨r,j,F⟩
  cases r
  · change swap i j * prod o = h ↔ prod o = swap i j * h
    exact ⟨fun q => (swap_mul_self_mul _ _ _).symm.trans (congrArg (swap i j * ·) q),
      fun q => (congrArg (swap i j * ·) q).trans (swap_mul_self_mul _ _ _)⟩
  · change prod o * swap i j = h ↔ prod o = h * swap i j
    exact ⟨fun q => (mul_swap_mul_self _ _ _).symm.trans (congrArg (· * swap i j) q),
      fun q => (congrArg (· * swap i j) q).trans (mul_swap_mul_self _ _ _)⟩

theorem kind_sign (c : Slot n) (i : I n) (o : Raw n) :
    (c.put o).sign i = if c.pos i then o.1 else !o.1 := by
  unfold Term.sign pos put
  dsimp only
  cases o.1 <;> cases neg c.right c.flags <;> cases odd (peak i) <;> rfl

def lower (i : I n) (d : ℕ) :=
  {c : Slot n // c.allowed i ∧ 0 < c.score i ∧ c.score i ≤ d}

instance (i : I n) (d : ℕ) : Fintype (lower i d) := by
  unfold lower
  infer_instance

def attach {a b : Kind} {i : I n} {h : P n} {d} (c : Slot n) (o : Raw n)
    (ok : c.allowed i) (v : valid a b o) (p : prod o = c.point i h)
    (g : grade o + c.score i = d) : Term.Outer a b i d h :=
  ⟨⟨c.put o,⟨ok.1,ok.2.1,ok.2.2,v⟩,(fixed _ _ _ _).mpr p,g⟩,rfl⟩

def lead (i j : I n) (b : Bool) : Slot n := ⟨!b,j,peak i⟩

theorem lead_ok {i j : I n} (b : Bool) (lt : j < i) :
    (lead i j b).allowed i := by simp [allowed,lead,lt.ne.symm,not_lt.mpr lt.le]

theorem lead_zero (i j : I n) (b : Bool) : (lead i j b).score i = 0 :=
  (loss_zero i (peak i) (by simp)).mpr rfl

theorem lead_sign (i j : I n) (b : Bool) (o : Raw n) :
    ((lead i j b).put o).sign i = if b then o.1 else !o.1 := by
  simp only [Term.sign,neg,put,lead]
  cases b <;> cases o.1 <;> cases odd (peak i) <;> rfl

theorem lead_point (i j : I n) (b : Bool) (h : P n) :
    (lead i j b).point i h = if b then swap i j*h else h*swap i j := by
  cases b <;> rfl

end Slot
namespace Star
open Slot
variable (a b : Kind) (i : I (n+1)) (d : ℕ) (h : P (n+1))

abbrev Entry (g : P (n+1)) (s : Bool) :=
  ↥((Iio i).filter fun j => (if s then swap i j * h else h * swap i j) = g)

abbrev Heads := Occ (Matrix.star i h).L (objects a b d)
abbrev Rest := Σ k : lower i d, objects a b (d - k.val.score i) (k.val.point i h)
abbrev Source := Heads a b i d h ⊕ ((Empty × Bool) ⊕ Rest a b i d h)

def top (g : P (n+1)) (s : Bool) (j : Entry i h g s) (o : objects a b d g) :
    Term.Outer a b i d h :=
  Slot.attach (lead i j.val s) o.val (lead_ok s (mem_Iio.mp (mem_filter.mp j.property).1))
    o.property.1 (o.property.2.1.trans (by
      rw [lead_point]; exact (mem_filter.mp j.property).2.symm))
    (by rw [lead_zero,add_zero,o.property.2.2])

def bot (k : lower i d) (o : objects a b (d - k.val.score i) (k.val.point i h)) :
    Term.Outer a b i d h :=
  Slot.attach k.val o.val k.property.1 o.property.1 o.property.2.1
    ((congrArg (· + k.val.score i) o.property.2.2).trans (Nat.sub_add_cancel k.property.2.2))

def push : Source a b i d h → Term.Outer a b i d h
  | .inl ⟨g,s,j,o⟩ => top a b i d h g s j o
  | .inr (.inl ⟨e,_⟩) => nomatch e
  | .inr (.inr ⟨k,o⟩) => bot a b i d h k o

theorem disjoint (g s j o k u)
    (e : top a b i d h g s j o = bot a b i d h k u) : False := by
  have eq : lead i j.val s = k.val := congrArg (fun x : Term.Outer a b i d h => Slot.read x.val.val) e
  have le := k.property.2.1
  rw [← eq,lead_zero] at le
  exact (lt_irrefl _) le

theorem inj : Function.Injective (push a b i d h) := by
  rintro (⟨g,s,j,o⟩ | (⟨w,_⟩ | ⟨k,v⟩)) (⟨g',s',j',o'⟩ | (⟨w',_⟩ | ⟨k',v'⟩)) e
  · have eq : o.val = o'.val := congrArg (fun x => x.val.val.item) e
    have eg : g=g' := o.property.2.1.symm.trans ((congrArg prod eq).trans o'.property.2.1)
    subst g'
    have es : (!s) = !s' := congrArg (fun x => x.val.val.right) e
    have es' : s=s' := by simpa using congrArg Bool.not es
    subst s'
    have ej : j=j' := Subtype.ext (congrArg (fun x => x.val.val.j) e)
    have eo : o=o' := Subtype.ext eq
    rw [ej,eo]
  · cases w'
  · exact False.elim (disjoint a b i d h _ _ _ _ _ _ e)
  · cases w
  · cases w
  · cases w
  · exact False.elim (disjoint a b i d h _ _ _ _ _ _ e.symm)
  · cases w'
  · have ek : k=k' := Subtype.ext (congrArg (fun x : Term.Outer a b i d h => Slot.read x.val.val) e)
    subst k'
    have ev : v=v' := Subtype.ext (congrArg (fun x => x.val.val.item) e)
    rw [ev]

theorem surj : Function.Surjective (push a b i d h) := by
  rintro ⟨⟨⟨e,r,j,F,o⟩,⟨ne,hi,hj,v⟩,hp,ht⟩,he⟩
  change e=r at he
  subst e
  let c : Slot (n+1) := ⟨r,j,F⟩
  have ac : c.allowed i := ⟨ne,hi,hj⟩
  have point : prod o = c.point i h := (fixed c _ _ _).mp hp
  change grade o + loss i F = d at ht
  by_cases zero : loss i F = 0
  · obtain ⟨lt,rfl⟩ := (loss_marked i j F hi hj ne).mp zero
    have val : (if !r then swap i j * h else h * swap i j) = prod o := by
      rw [← lead_point]
      exact (congrArg (fun t => Slot.point i h t)
        (show lead i j (!r) = c from by simp [lead,c])).trans point.symm
    let u : Entry i h (prod o) (!r) := ⟨j,mem_filter.mpr ⟨mem_Iio.mpr lt,val⟩⟩
    have t : grade o = d := by omega
    refine ⟨.inl ⟨prod o,!r,u,⟨o,v,rfl,t⟩⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (lead i j (!r)).put o = _
    simp [lead,put]
  · have low : 0 < c.score i := Nat.pos_of_ne_zero zero
    have diff : grade o + c.score i = d := ht
    let k : lower i d := ⟨c,ac,low,by omega⟩
    have gr : grade o = d-c.score i := by omega
    exact ⟨.inr (.inr ⟨k,⟨o,v,point,gr⟩⟩),rfl⟩

def plate : Plate (objects a b) (tag a b) (Matrix.star i h) d where
  I := Empty
  fi := inferInstance
  E := lower i d
  fe := inferInstance
  idx k := k.val.point i h
  next k := d - k.val.score i
  drop k := Nat.sub_lt (lt_of_lt_of_le k.property.2.1 k.property.2.2) k.property.2.1
  pos k := k.val.pos i
  localSwap := by
    let e := Equiv.ofBijective (push a b i d h) ⟨inj a b i d h,surj a b i d h⟩
    apply Pair.carry (Term.external a b i d h) e
    rintro (⟨g,s,j,o⟩ | (⟨w,_⟩ | ⟨k,v⟩))
    · change sign (Matrix.star i h).L (objects a b d) (tag a b d) ⟨g,s,j,o⟩ =
        ((lead i j.val s).put o.val).sign i
      rw [lead_sign]
      cases s <;> rfl
    · cases w
    · exact (kind_sign k.val i v.val).symm

end Star
#print axioms Star.inj
#print axioms Star.surj
#print axioms Star.plate
end SupportedSwap.Mark
