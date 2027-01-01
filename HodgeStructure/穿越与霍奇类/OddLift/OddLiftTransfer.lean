import OddLiftTensor

namespace OddLift

open Matrix Module TensorProduct

variable {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem same_matrix (A : Matrix ι ι F) :
    (algebraMap L (L ⊗[F] E)).mapMatrix ((algebraMap F L).mapMatrix A) =
    (other (F := F) (L := L)).mapMatrix ((algebraMap F E).mapMatrix A) := by
  ext i j
  exact same_base (A i j)

theorem tensor_fits {A : Matrix ι ι F} {H : Matrix ι ι E}
    (h : Fits ((algebraMap F E).mapMatrix A) H) :
    Fits ((algebraMap L (L ⊗[F] E)).mapMatrix ((algebraMap F L).mapMatrix A))
      ((other (F := F) (L := L)).mapMatrix H) := by
  rw [same_matrix]
  exact push _ h

end OddLift
