import KSFullOuterTensor

namespace KSOuter
open KSSeed Finset
open scoped Matrix
noncomputable section

abbrev Ambient (B : Type*) := B → Pair
abbrev Lattice (B : Type*) := B → Period

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]

def embed (a : Lattice B) : Ambient B := fun b => displacement (a b)

omit [Fintype B] in
theorem embedAdd (a c : Lattice B) : embed (a+c) = embed a+embed c :=
  funext fun b => displace (a b) (c b)

omit [Fintype B] in
theorem embedNat (a : Lattice B) (n : ℕ) : embed (n • a) = (n:ℂ) • embed a :=
  funext fun b => KSDegree.repeatPeriod n (a b)

omit [Fintype B] in
theorem embedZero : embed (0 : Lattice B) = 0 := by
  funext b
  simp [embed,displacement]

structure Slot (B : Type*) [Fintype B] where
  form : Ambient B →L[ℂ] Pair
  row : Lattice B →+ Period
  commutes : ∀ a, form (embed a) = displacement (row a)
  offset : Pair
  seed : LatticeMap
  dual : Bool

namespace Slot
variable (u : Slot B)

def value (x : Ambient B) := u.form x+u.offset

def transport (a : Lattice B) (x : Ambient B) := block u.seed u.dual (u.row a) (u.value x)

theorem addition (x : Ambient B) (a : Lattice B) :
    u.value (x+embed a) = u.value x+displacement (u.row a) := by
  rw [value,value,map_add,u.commutes,add_right_comm]

theorem law (a c : Lattice B) (x : Ambient B) :
    u.transport (a+c) x = u.transport a (x+embed c)*u.transport c x := by
  rw [transport,transport,transport,u.addition,map_add,blockLaw]

theorem idle (a : Lattice B) (h : u.row a=0) (x : Ambient B) : u.transport a x = 1 := by
  rw [transport,h,blockZero]

theorem regular (a : Lattice B) (i j : Fin 2) :
    Differentiable ℂ (fun x => u.transport a x i j) :=
  (blockAnalytic u.seed u.dual (u.row a) i j).comp (u.form.differentiable.add_const u.offset)

end Slot

variable (F : I → Slot B)

def transition (a : Lattice B) (x : Ambient B) : Tensor I :=
  tensor (fun i => (F i).transport a x)

theorem law (a b : Lattice B) (x : Ambient B) :
    transition F (a+b) x = transition F a (x+embed b)*transition F b x := by
  simp only [transition,Slot.law,tensorProd]

omit [DecidableEq I] in
theorem identity (x : Ambient B) : transition F 0 x = 1 := by
  have e (i) : (F i).transport 0 x=1 := (F i).idle _ (map_zero _) _
  simp only [transition,e,tensorOne]

theorem inverse (a : Lattice B) (x : Ambient B) :
    transition F (-a) (x+embed a)*transition F a x = 1 := by
  rw [←law,neg_add_cancel,identity]

structure Splits (i : I) where
  lift : Pair →L[ℂ] Ambient B
  latticeLift : Period →+ Lattice B
  commutes : ∀ a, lift (displacement a) = embed (latticeLift a)
  n : ℕ
  hn : 0 < n
  selected : ∀ v, (F i).form (lift v) = (n:ℂ) • v
  other : ∀ j, j ≠ i → ∀ v, (F j).form (lift v) = 0

end
end KSOuter