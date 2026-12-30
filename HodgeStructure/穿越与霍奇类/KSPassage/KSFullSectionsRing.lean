import KSFullLawsMiddle

namespace KSSections
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

abbrev Open := TopologicalSpace.Opens V

variable (U : Open)

def extend {R : Type} [Zero R] (f : U → R) (z : V) :=
  if h : z ∈ U then f ⟨z,h⟩ else 0

theorem inside {R : Type} [Zero R] (f : U → R) {z : V} (h : z ∈ U) :
    extend U f z = f ⟨z,h⟩ := dite_eq_left h

def ring : Subring (U → ℂ) where
  carrier := {x | ∀ z ∈ U, germ z (extend U x)}
  zero_mem' := by
    intro z h
    apply (scalar 0).congr
    filter_upwards [U.isOpen.mem_nhds h] with x u
    exact (inside U 0 u).symm
  one_mem' := by
    intro z h
    apply (scalar 1).congr
    filter_upwards [U.isOpen.mem_nhds h] with x u
    exact (inside U 1 u).symm
  add_mem' := by
    intro f g a b z h
    apply ((a z h).add (b z h)).congr
    filter_upwards [U.isOpen.mem_nhds h] with x u
    rw [Pi.add_apply,inside U _ u,inside U _ u,inside U _ u]
    rfl
  neg_mem' := by
    intro f a z h
    apply (a z h).neg.congr
    filter_upwards [U.isOpen.mem_nhds h] with x u
    rw [Pi.neg_apply,inside U _ u,inside U _ u]
    rfl
  mul_mem' := by
    intro f g a b z h
    apply ((a z h).mul (b z h)).congr
    filter_upwards [U.isOpen.mem_nhds h] with x u
    rw [Pi.mul_apply,inside U _ u,inside U _ u,inside U _ u]
    rfl

variable {U} {W : Open}

def restrictScalar (h : U ≤ W) : ring W →+* ring U where
  toFun f := ⟨fun z => f.val ⟨z.val,h z.property⟩,by
    intro z p
    apply (f.property z (h p)).congr
    filter_upwards [U.isOpen.mem_nhds p] with y q
    rw [inside W _ (h q),inside U _ q]⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end
end KSSections