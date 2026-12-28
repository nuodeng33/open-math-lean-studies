module

public import StructureCompetition.Physical45.Fraction

/-! NIL-PHYSICAL-44. Pure shape is a fixed bounded linear map on the 21 ordinary coefficients of the lower factor. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

abbrev Factor := EuclideanSpace ℝ (Fin 21)
abbrev Shape := Fin 4 → ℝ

def read21 : Factor ≃L[ℝ] (Fin 21 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _

def factor (p : ℝ[X]) := read21.symm (coordinates 21 p)

lemma make21_add (x y : Fin 21 → ℝ) : make (x+y) = make x + make y := by
  simp [make,add_mul,Finset.sum_add_distrib]
lemma make21_smul (r : ℝ) (x : Fin 21 → ℝ) : make (r • x) = r • make x := by
  simp [make,smul_eq_C_mul,Finset.mul_sum,mul_assoc]
def build21 : (Fin 21 → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun := make
  map_add' := make21_add
  map_smul' := make21_smul

namespace Center
variable (y : Center)

def proj4 : ℝ[X] →ₗ[ℝ] Shape :=
  LinearMap.pi (fun i : Fin 4 => entry y.a y.b y.c (16-4*i.val))

def observe : Factor →L[ℝ] Shape :=
  (y.proj4.comp (build21.comp read21.toLinearEquiv.toLinearMap)).toContinuousLinearMap

lemma factor_obs {p : ℝ[X]} (h : p.natDegree ≤ 20) :
    y.observe (factor p) = y.proj4 p := by
  change y.proj4 (make (read21 (read21.symm _))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,make_inv (h.trans_lt (by decide))]

lemma four_bound {p q : ℝ[X]} (hp : p.natDegree ≤ 20) (hq : q.natDegree ≤ 20) :
    dist (y.proj4 p) (y.proj4 q) ≤ (‖y.observe‖+1)*dist (factor p) (factor q) := by
  rw [← y.factor_obs hp,← y.factor_obs hq,dist_eq_norm,←map_sub,dist_eq_norm]
  exact (y.observe.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem factor_separated {p q : ℝ[X]} {δ : ℝ} (hp : p.natDegree ≤ 20) (hq : q.natDegree ≤ 20)
    (h : δ < dist (y.proj4 p) (y.proj4 q)) :
    δ / (‖y.observe‖ + 1) < dist (factor p) (factor q) :=
  (div_lt_iff₀' (by positivity)).mpr (h.trans_le (y.four_bound hp hq))

end Center

end
end StructureCompetition.Physical45
