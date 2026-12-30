import KSFullUnit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace KSEnergy
open KSClifford Finset Metric
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section

theorem strictOpen {Y H : Type*} [TopologicalSpace Y] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] (f : Y → H → ℝ)
    (hc : Continuous (fun p : Y × H => f p.1 p.2))
    (hs : ∀ y x (r : ℝ), f y (r • x) = r^2 * f y x) :
    IsOpen { y | ∀ x, x ≠ 0 → 0 < f y x } := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  have h : ({y} : Set Y) ×ˢ sphere (0:H) 1 ⊆ { p : Y × H | 0 < f p.1 p.2 } := by
    rintro ⟨z,x⟩ ⟨(rfl : z=y),hx⟩
    apply hy x
    intro e
    change x ∈ sphere (0:H) 1 at hx
    rw [e,mem_sphere,dist_self] at hx
    exact zero_ne_one hx
  obtain ⟨U,V,u,_,z,w,k⟩ := generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _)
      (isOpen_lt continuous_const hc) h
  refine ⟨U,?_,u,z rfl⟩
  intro a ha x hx
  have b : (‖x‖⁻¹:ℝ) • x ∈ sphere (0:H) 1 := by
    rw [mem_sphere,dist_zero_right]
    simpa using norm_smul_inv_norm (𝕜:=ℝ) hx
  have r : 0 < f a (‖x‖⁻¹ • x) := k (show (a,‖x‖⁻¹ • x) ∈ U ×ˢ V from ⟨ha,w b⟩)
  rw [hs] at r
  exact pos_of_mul_pos_right r (sq_nonneg _)

variable {N : Type*} [Fintype N]

theorem energyScale (G A : Mat ℝ N) (r : ℝ) :
    energy G (r • A) = r^2 * energy G A := by
  simp only [energy,scalar,Matrix.transpose_smul,mul_smul_comm,smul_mul_assoc,smul_smul,
    Matrix.trace_smul,smul_eq_mul,pow_two,mul_assoc]

theorem faithfulOpen : IsOpen { G : Mat ℝ N | faithful G } := by
  have hc : Continuous (fun x : Mat ℝ N × Mat ℝ N => energy x.1 x.2) := by
    unfold energy scalar
    fun_prop
  exact strictOpen energy hc energyScale

def metricPositive (G : Mat ℝ N) := ∀ x : N → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x)

theorem metricOpen : IsOpen { G : Mat ℝ N | metricPositive G } := by
  apply strictOpen (fun (G : Mat ℝ N) (x : N → ℝ) => x ⬝ᵥ (G *ᵥ x))
  · simp only [Matrix.mulVec,dotProduct]
    fun_prop
  intro G x r
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

theorem metricPosDef {G : Mat ℝ N} (h : metricPositive G) (g : Gᵀ = G) : G.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · change Gᴴ = G
    simpa using g
  intro x hx
  simpa using h x hx

variable [DecidableEq N]

theorem faithfulOne : faithful (1:Mat ℝ N) := by
  intro F hz
  have h : ∃ i j, F i j ≠ 0 := by
    by_contra! e
    exact hz (Matrix.ext e)
  obtain ⟨i,j,e⟩ := h
  simp only [energy,scalar,one_mul,mul_one,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.transpose_apply,←pow_two]
  exact sum_pos' (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    ⟨j,mem_univ j,sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero e⟩⟩

theorem metricOne : metricPositive (1:Mat ℝ N) := by
  intro x h
  rw [Matrix.one_mulVec]
  have e : ∃ i, x i ≠ 0 := by
    by_contra! e
    exact h (funext e)
  obtain ⟨i,hi⟩ := e
  simp only [dotProduct,←pow_two]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩

end
end KSEnergy
