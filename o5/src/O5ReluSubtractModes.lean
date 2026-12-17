module

public import O5ReluPhysicalPackedFlow

@[expose] public section

/-! Subtract the retained eigenmodes from the actual ReLU Euclidean
equation. A face-switching residual keeps exactly the same physical
error, with no derivative taken of the switch labels. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open MAIS.O5Exponential
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_modeSum_exact (S : Finset X) (r : X → ℝ) (w : X → E) (t : ℝ) :
    HasDerivAt (modeSum S r w) (modeSum S r (fun i => (r i) • w i) t) t := by
  have h (i : X) (_ : i ∈ S) :
      HasDerivAt (fun s : ℝ => Real.exp (r i*s) • w i)
        (Real.exp (r i*t) • (r i • w i)) t := by
    simpa only [id_eq,mul_one,smul_smul] using
      ((((hasDerivAt_id t).const_mul (r i)).exp).smul_const (w i))
  exact HasDerivAt.fun_sum h

theorem hasDerivAt_eigen_modeSum (A : E →L[ℝ] E)
    (S : Finset X) (r : X → ℝ) (w : X → E) (t : ℝ)
    (he : ∀ i ∈ S, A (w i) = (r i) • w i) :
    HasDerivAt (modeSum S r w) (A (modeSum S r w t)) t := by
  rw [modeSum_map]
  have h : modeSum S r (fun i => A (w i)) t = modeSum S r (fun i => (r i) • w i) t := by
    unfold modeSum
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun z : E => Real.exp (r i*t) • z) (he i hi)
  rw [h]
  exact hasDerivAt_modeSum_exact S r w t

theorem ae_subtract_invariant_prefix (A : F → E →L[ℝ] E) (face : ℝ → F)
    (u err : ℝ → E) (S : Finset X) (r : X → ℝ) (w : X → E) (T : ℝ)
    (hu : ∀ᵐ t : ℝ, T < t → HasDerivAt u (A (face t) (u t)+err t) t)
    (he : ∀ᵐ t : ℝ, T < t → ∀ i ∈ S, A (face t) (w i) = (r i) • w i) :
    let y := u - modeSum S r w
    ∀ᵐ t : ℝ, T < t → HasDerivAt y (A (face t) (y t)+err t) t := by
  dsimp only
  filter_upwards [hu,he] with t hut het ht
  have hP := hasDerivAt_eigen_modeSum (A (face t)) S r w t (het ht)
  refine ((hut ht).sub hP).congr_deriv ?_
  simp only [Pi.sub_apply,map_sub]
  abel

#print axioms ae_subtract_invariant_prefix
end
end MAIS.O5ExponentialAngular
