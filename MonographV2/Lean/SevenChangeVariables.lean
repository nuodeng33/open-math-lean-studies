import SevenJacobian
import Mathlib.MeasureTheory.Function.Jacobian
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section

theorem weightedChart_injOn {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (hσ : σ≠0)
    (hw : 0<w 0) :
    InjOn (weightedChart w σ) {x : Fin (n+1)→ℝ | 0<x 0} := by
  intro x hx y hy hxy
  have hx0 : 0<x 0:=hx
  have hy0 : 0<y 0:=hy
  have hh := congrFun hxy 0
  simp only [weightedChart,ite_true] at hh
  have hr : x 0=y 0 := (pow_left_inj₀ hx0.le hy0.le hw.ne').mp
    (mul_left_cancel₀ hσ hh)
  funext i
  by_cases hi : i=0
  · subst i; exact hr
  · have he := congrFun hxy i
    simp only [weightedChart,hi,ite_false,hr] at he
    exact mul_right_cancel₀ (pow_ne_zero _ hy0.ne') he

theorem weightedDerivative_det {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ)
    (hw : 0<w 0) :
    (weightedDerivative w σ x).det=σ*(w 0:ℝ)*x 0^((∑ i,w i)-1) := by
  change LinearMap.det (weightedDerivative w σ x).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  exact weightedJac_det w σ x hw

/-- Actual change-of-variables theorem on any measurable radial chart
domain. The Jacobian is the exactly computed derivative determinant,
not a separately assumed density. -/
theorem weightedChart_lintegral {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ)
    (hσ : |σ|=1) (hw : 0<w 0) {s : Set (Fin (n+1)→ℝ)}
    (hs : MeasurableSet s) (hpos : ∀ x∈s, 0<x 0)
    (g : (Fin (n+1)→ℝ)→ℝ≥0∞) :
    (∫⁻ y in weightedChart w σ '' s, g y) =
      ∫⁻ x in s, ENNReal.ofReal ((w 0:ℝ)*x 0^((∑ i,w i)-1))*g (weightedChart w σ x) := by
  have hsn : σ≠0 := by intro hz; rw [hz,abs_zero] at hσ; norm_num at hσ
  have hsubset : s ⊆ {x | 0<x 0} := fun x hx=>hpos x hx
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x _ => (weightedChart_hasFDerivAt w σ x).hasFDerivWithinAt)
    ((weightedChart_injOn w σ hsn hw).mono hsubset) g]
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict hs] with x hx
  rw [weightedDerivative_det w σ x hw,abs_mul,abs_mul,hσ,one_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (pow_nonneg (hpos x hx).le _)]

theorem sevenTK_injOn (R c σ τ : ℝ) (hR : 0<R) (hσ : σ≠0) (hτ : τ≠0) :
    InjOn (sevenTKChart R c σ τ) {x : Fin 2→ℝ | 0<x 0} := by
  intro x hx y hy hxy
  have hx0 : 0<x 0:=hx
  have hy0 : 0<y 0:=hy
  have hh := congrFun hxy 0
  change σ*R^3*(x 0)^2=σ*R^3*(y 0)^2 at hh
  have h0 : x 0=y 0 := (pow_left_inj₀ hx0.le hy0.le (by norm_num : (2:ℕ)≠0)).mp
    (mul_left_cancel₀ (mul_ne_zero hσ (pow_ne_zero _ hR.ne')) hh)
  have h1 := congrFun hxy 1
  change c*σ*R^3*(x 0)^2+τ*R^5*x 0*x 1=
    c*σ*R^3*(y 0)^2+τ*R^5*y 0*y 1 at h1
  rw [h0] at h1
  have h2 : x 1=y 1 :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hτ (pow_ne_zero _ hR.ne')) hy0.ne') (add_left_cancel h1)
  funext i
  fin_cases i
  · exact h0
  · exact h2

theorem sevenTKDerivative_det (R c σ τ : ℝ) (x:Fin 2→ℝ) :
    (sevenTKDerivative R c σ τ x).det=2*σ*τ*R^8*(x 0)^2 := by
  change LinearMap.det (sevenTKDerivative R c σ τ x).toLinearMap = _
  rw [←LinearMap.det_toMatrix']
  exact sevenTKJac_det R c σ τ x

theorem sevenTK_lintegral (R c σ τ : ℝ) (hR : 0<R) (hsig : |σ|=1) (htau : |τ|=1)
    {s : Set (Fin 2→ℝ)} (hs : MeasurableSet s) (hpos : ∀ x∈s, 0<x 0)
    (g : (Fin 2→ℝ)→ℝ≥0∞) :
    (∫⁻ y in sevenTKChart R c σ τ '' s, g y) =
      ∫⁻ x in s, ENNReal.ofReal (2*R^8*(x 0)^2)*g (sevenTKChart R c σ τ x) := by
  have hsn : σ≠0 := by intro hz; rw [hz,abs_zero] at hsig; norm_num at hsig
  have htn : τ≠0 := by intro hz; rw [hz,abs_zero] at htau; norm_num at htau
  have hsubset : s ⊆ {x | 0<x 0} := fun x hx=>hpos x hx
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x _ => (sevenTK_hasFDerivAt R c σ τ x).hasFDerivWithinAt)
    ((sevenTK_injOn R c σ τ hR hsn htn).mono hsubset) g]
  apply lintegral_congr
  intro x
  rw [sevenTKDerivative_det,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    hsig,htau,abs_of_nonneg (pow_nonneg hR.le _),abs_of_nonneg (sq_nonneg _),mul_one,mul_one]

#print axioms weightedChart_lintegral
#print axioms sevenTK_lintegral
end
end ChapterSixVolume
