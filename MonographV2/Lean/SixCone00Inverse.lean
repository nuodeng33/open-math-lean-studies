import SixCone00InputData
import DyadicMatrix
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def sixCone00Bint:Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j=>(sixCone00Braw.getD i.val #[]).getD j.val 0
def sixCone00Cint:Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j=>(sixCone00InverseRaw.getD i.val #[]).getD j.val 0
theorem sixCone00Inverse_check : ∀ i j:Fin 12, (∑ k, sixCone00Bint i k*sixCone00Cint k j)%1009 = if i=j then 1 else 0:=by
  decide +kernel
def sixCone00Breal:Matrix (Fin 12) (Fin 12) ℝ :=
  ((sixCone00Bden:ℝ)⁻¹)•sixCone00Bint.map (fun x:ℤ=>(x:ℝ))
theorem sixCone00Breal_det_ne_zero:sixCone00Breal.det≠0:=
  dyadicMatrix_det_ne_zero sixCone00Bint sixCone00Cint sixCone00Bden (by decide +kernel) sixCone00Inverse_check
theorem sixCone00Breal_injective:Function.Injective sixCone00Breal.mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero sixCone00Breal_det_ne_zero
#print axioms sixCone00Inverse_check
#print axioms sixCone00Breal_det_ne_zero
end
end ChapterSixVolume
