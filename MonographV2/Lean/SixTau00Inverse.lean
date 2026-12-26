import SixTau00InputData
import DyadicMatrix
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def sixTau00Bint:Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j=>(sixTau00Braw.getD i.val #[]).getD j.val 0
def sixTau00InverseRaw:Array (Array ℤ):=#[#[116,407,894,423,268,366,463,879,205,803,56,446],
#[917,849,107,781,402,85,854,807,345,98,911,76],
#[45,943,176,843,281,197,0,803,769,655,489,999],
#[2,302,420,959,46,192,523,251,649,377,38,639],
#[880,632,494,765,994,46,274,160,30,271,94,9],
#[753,907,136,42,786,229,895,168,378,910,767,220],
#[704,532,672,336,144,737,178,779,402,640,393,616],
#[959,975,395,420,582,753,975,856,70,906,103,217],
#[850,85,6,677,857,259,197,107,508,507,739,311],
#[759,103,48,646,156,622,486,982,746,815,116,714],
#[878,347,599,526,604,167,744,847,539,608,867,627],
#[825,602,397,610,959,245,853,484,124,162,743,905]]
def sixTau00Cint:Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j=>(sixTau00InverseRaw.getD i.val #[]).getD j.val 0
theorem sixTau00Inverse_check : ∀ i j:Fin 12, (∑ k, sixTau00Bint i k*sixTau00Cint k j)%1009 = if i=j then 1 else 0:=by
  decide +kernel
def sixTau00Breal:Matrix (Fin 12) (Fin 12) ℝ :=
  ((sixTau00Bden:ℝ)⁻¹)•sixTau00Bint.map (fun x:ℤ=>(x:ℝ))
theorem sixTau00Breal_det_ne_zero:sixTau00Breal.det≠0:=
  dyadicMatrix_det_ne_zero sixTau00Bint sixTau00Cint sixTau00Bden (by decide +kernel) sixTau00Inverse_check
theorem sixTau00Breal_injective:Function.Injective sixTau00Breal.mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero sixTau00Breal_det_ne_zero
#print axioms sixTau00Inverse_check
#print axioms sixTau00Breal_det_ne_zero
end
end ChapterSixVolume
