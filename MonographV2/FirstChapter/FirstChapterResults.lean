module

public import MatrixCertificates.MultiplicationChartDimension
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-! Two statements in Chapter 1. The secant matrix may depend on both points.
For the polynomial cover, the conclusion concerns the closure of the whole family. -/
@[expose] public section
namespace MultiplicationBudget
namespace Secants
open scoped Matrix Matrix.Norms.Operator NNReal

/-- The operator norm here is the maximum absolute row sum. The norm on the
vectors is the maximum of the absolute values of their entries. -/
theorem row_norm {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ) :
    ‖B‖ = ((Finset.univ : Finset (Fin s)).sup fun i => ∑ j, ‖B i j‖₊ : ℝ≥0) :=
  Matrix.linfty_opNorm_def B

/-- Closed cubes and a non-strict budget inequality. The map need not
be differentiable. No common choice of secant matrix is required. -/
theorem uniform_secant_inverse {s : ℕ} (F : (Fin s → ℝ) → (Fin s → ℝ))
    (z e : Fin s → ℝ) (B : Matrix (Fin s) (Fin s) ℝ) (hB : IsUnit B)
    {r ε η : ℝ} (hη : η < 1)
    (secant : ∀ w : Fin s → ℝ, ‖w-z‖ ≤ r → ∀ w' : Fin s → ℝ, ‖w'-z‖ ≤ r →
      ∃ J : Matrix (Fin s) (Fin s) ℝ, F w - F w' = J *ᵥ (w-w') ∧ ‖1-B*J‖ ≤ η)
    (budget : ‖B *ᵥ (F z-e)‖ + ‖B‖ * ε + η * r ≤ r)
    (y : Fin s → ℝ) (hy : ‖y-e‖ ≤ ε) :
    ∃ w : Fin s → ℝ, ‖w-z‖ ≤ r ∧ F w = y := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hy
  have hr : 0 ≤ r := by
    have hh : 0 ≤ (1-η)*r := by
      nlinarith [norm_nonneg (B *ᵥ (F z-e)), mul_nonneg (norm_nonneg B) hε]
    exact nonneg_of_mul_nonneg_right hh (sub_pos.mpr hη)
  have hzz : ‖z-z‖ ≤ r := by simpa using hr
  have hnon : 0 ≤ η := (norm_nonneg _).trans (secant z hzz z hzz).choose_spec.2
  let T : (Fin s → ℝ) → (Fin s → ℝ) := fun w => w - B *ᵥ (F w-y)
  let Q := Metric.closedBall z r
  have mem (w : Fin s → ℝ) : w ∈ Q ↔ ‖w-z‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have lip (w : Fin s → ℝ) (hw : w ∈ Q) (v : Fin s → ℝ) (hv : v ∈ Q) :
      ‖T w - T v‖ ≤ η * ‖w-v‖ := by
    obtain ⟨J, eq, bound⟩ := secant w ((mem _).mp hw) v ((mem _).mp hv)
    have he : T w - T v = (1 - B*J) *ᵥ (w-v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← eq]
      simp only [T, Matrix.mulVec_sub]
      abel
    rw [he]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  have center : ‖T z-z‖ ≤ ‖B *ᵥ (F z-e)‖ + ‖B‖ * ε := by
    have he : T z-z = -(B *ᵥ (F z-e) - B *ᵥ (y-e)) := by
      simp only [T, Matrix.mulVec_sub]
      abel
    rw [he, norm_neg]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      ((Matrix.linfty_opNorm_mulVec B (y-e)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg B))))
  have hz : z ∈ Q := (mem _).mpr hzz
  have maps : Set.MapsTo T Q Q := by
    intro w hw
    apply (mem _).mpr
    have h := (lip w hw z hz).trans (mul_le_mul_of_nonneg_left ((mem _).mp hw) hnon)
    have triangle : ‖T w-z‖ ≤ ‖T w-T z‖ + ‖T z-z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (T w) (T z) z
    linarith
  let ratio : NNReal := ⟨η, hnon⟩
  have hcontract : ContractingWith ratio (maps.restrict T Q Q) := by
    refine ⟨hη, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨w,hw⟩ ⟨v,hv⟩
    change ‖T w-T v‖ ≤ η * ‖w-v‖
    exact lip w hw v hv
  obtain ⟨w,hw,hfix,-,-⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps hcontract hz (edist_ne_top _ _)
  have he : T w = w := hfix
  have zero : B *ᵥ (F w-y) = 0 := sub_eq_self.mp he
  rw [Matrix.mulVec_sub] at zero
  exact ⟨w,(mem _).mp hw,Matrix.mulVec_injective_of_isUnit hB (sub_eq_zero.mp zero)⟩

#print axioms row_norm
#print axioms uniform_secant_inverse
end Secants

namespace Dimension
open MvPolynomial

/-- The common polynomial for a finite cover by lower-dimensional real
polynomial images. Each chart can have its own parameter count. -/
theorem finite_real_cover_eliminates {κ : Type*} [Fintype κ] {r : ℕ}
    (counts : κ → ℕ) (small : ∀ k, counts k < r+1)
    (charts : (k : κ) → Fin (r+1) → MvPolynomial (Fin (counts k)) ℝ)
    (S : Set (Fin (r+1) → ℝ))
    (covers : ∀ v ∈ S, ∃ k, ∃ u : Fin (counts k) → ℝ, ∀ i,
      v i = eval u (charts k i)) :
    ∃ P : MvPolynomial (Fin (r+1)) ℝ, P ≠ 0 ∧ ∀ v ∈ closure S, eval v P = 0 := by
  classical
  choose q hq hzero using fun k => chart_relation (small k) (charts k)
  let P := ∏ k, q k
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hq i)
  have van : ∀ v ∈ S, eval v P = 0 := by
    intro v hv
    obtain ⟨k,u,ev⟩ := covers v hv
    have eqv : v = fun i => eval u (charts k i) := funext ev
    have ep : eval v (q k) = 0 := eqv ▸ hzero k u
    dsimp [P]
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ k) ep]
  have all : closure S ⊆ {v | eval v P = 0} :=
    closure_minimal van (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
  exact ⟨P,hp,fun _ hv => all hv⟩

#print axioms finite_real_cover_eliminates
end Dimension
end MultiplicationBudget
