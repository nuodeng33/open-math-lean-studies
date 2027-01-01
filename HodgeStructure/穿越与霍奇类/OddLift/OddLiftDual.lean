import OddLiftInput

namespace OddLift

open Matrix Module TensorProduct

variable {L S ι : Type*} [Field L] [CommRing S] [Algebra L S] [Fintype ι] [DecidableEq ι]

theorem test_entry (f : S →ₗ[L] L) (b : L) (x : S) :
    f (algebraMap L S b * x) = b * f x := by
  rw [← Algebra.smul_def, map_smul,smul_eq_mul]

theorem test_vector (f : S →ₗ[L] L) {A : Matrix ι ι L} {a : L} {w : ι → S}
    (h : (algebraMap L S).mapMatrix A *ᵥ w = algebraMap L S a • w) :
    A *ᵥ (f ∘ w) = a • (f ∘ w) := by
  funext i
  have hi := congrArg f (congrFun h i)
  change f (∑ j, algebraMap L S (A i j) * w j) = f (algebraMap L S a * w i) at hi
  simp only [map_sum,test_entry] at hi
  exact hi

end OddLift
