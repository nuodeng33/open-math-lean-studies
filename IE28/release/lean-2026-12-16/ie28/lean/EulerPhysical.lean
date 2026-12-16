import EulerBranch
import CompressionSolutions

/-! Transport the analytic Euler branch to actual positive physical
spectral solutions and take the true mark limit at the collision. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

theorem polynomial_chart_unity_spectrum {n : ℕ} (hn : 0 < n) (y g : Fin (n+1) → ℝ) (ρ : ℝ)
    (hy : Function.Injective y) (hρ : 0 < ρ) (hR : ρ^(n+1) = (Nat.factorial (n+1) : ℝ))
    (hc : ∀ i, shiftToOne y i ≠ 0)
    (hP : ∏ i, (coeffPolynomial g).eval (y i) = 1)
    (hS : ∀ j : Fin n, plusCoefficient (companionPolynomial y g*shiftedEuler) (j.val+1) =
      ((n+1).choose (j.val+1) : ℝ)*ρ^(j.val+1)) :
    (diagonal (scaledNodalWeights y g ρ)*physicalK (shiftToOne y)).charpoly = (X-1)^(n+1) := by
  let T := shiftedChartMap y
  let B := companionPolynomial y g*shiftedEuler
  let d := scaledNodalWeights y g ρ
  let M := diagonal d*physicalK (shiftToOne y)
  have hT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp (shiftedChartMap_isUnit y hy)
  have HB : (ρ • M)*T = T*B :=
    actual_compressed_B_chart (by omega) y g ρ hy hρ.ne' hc
  have HB' : ρ • M = T*B*T⁻¹ := by rw [← HB,Matrix.mul_nonsing_inv_cancel_right _ _ hT]
  have hChar : (ρ • M).charpoly = B.charpoly := by
    rw [HB', Matrix.charpoly_mul_comm,Matrix.nonsing_inv_mul_cancel_left _ _ hT]
  apply physical_unity_spectrum_of_coefficients
  intro j hj
  by_cases hJ : j = n+1
  · subst j
    have hC : Function.Injective (shiftToOne y) := fun i j h => hy (by simpa [shiftToOne] using h)
    have hDet : M.det = 1 := by
      have hD : ∏ i, d i = ((∏ i, shiftToOne y i)*(∏ i, (coeffPolynomial g).eval (y i)))/ρ^(n+1) := by
        simp only [d,scaledNodalWeights,Finset.prod_div_distrib,Finset.prod_mul_distrib,
          Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      change (diagonal d * physicalK (shiftToOne y)).det = 1
      rw [Matrix.det_mul,Matrix.det_diagonal,hD,hP,mul_one,hR,physicalK_det _ hC hc]
      have hh : ∏ i, shiftToOne y i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
      field_simp [hh,show (Nat.factorial (n+1) : ℝ) ≠ 0 by positivity]
    rw [plusCoefficient_card_det,hDet,Nat.choose_self,Nat.cast_one]
  · by_cases hj0 : j = 0
    · subst j
      unfold plusCoefficient
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change (det (1+(X : ℝ[X]) • M.map Polynomial.C)).eval 0 = _
      rw [eval_det_add_X_smul,Matrix.det_one]
      simp
    · let k : Fin n := ⟨j-1,by omega⟩
      have he : k.val+1=j := by dsimp [k]; omega
      have HS := hS k
      rw [he] at HS
      have H := plusCoefficient_eq_of_charpoly hChar j
      rw [plusCoefficient_scale,HS,mul_comm ((n+1).choose j : ℝ)] at H
      exact mul_left_cancel₀ (pow_ne_zero _ hρ.ne') H

open private IE28.local_companion IE28.local_companionPoly from ConfluentSmooth in
theorem euler_mark_continuousAt {m : ℕ} (x p : Fin m → ℝ) (g : ℝ → Fin m → ℝ)
    (h0 : g 0 = p) (hg : ContDiffAt ℝ ω g 0) (ρ : ℝ) (k : ℕ) :
    Tendsto (fun δ => shiftedMark (branchNodes x δ) (g δ) ρ k) (𝓝 0) (𝓝 (shiftedMark 0 p ρ k)) := by
  let Z : ℝ → ConfluentParams m := fun δ => (δ,g δ,0)
  have hZ : ContDiffAt ℝ ω Z 0 :=
    ContDiffAt.prodMk contDiffAt_id (hg.prodMk contDiffAt_const)
  have hN (i j : Fin m) : ContinuousAt (fun δ => nodeCompanion (branchNodes x δ) i j) 0 :=
    ((IE28.local_companion x (Z 0) i j).comp 0 hZ).continuousAt
  have hG (i j : Fin m) : ContinuousAt
      (fun δ => companionPolynomial (branchNodes x δ) (g δ) i j) 0 :=
    ((IE28.local_companionPoly x (Z 0) i j).comp 0 hZ).continuousAt
  have hN' : ContinuousAt (fun δ => nodeCompanion (branchNodes x δ)) 0 :=
    continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (hN i))
  have hG' : ContinuousAt (fun δ => companionPolynomial (branchNodes x δ) (g δ)) 0 :=
    continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (hG i))
  have ht : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => trace A) := continuous_id.matrix_trace
  have HH : ContinuousAt (fun δ => shiftedMark (branchNodes x δ) (g δ) ρ k) 0 := by
    apply ht.continuousAt.comp
    exact (((hG'.mul continuousAt_const).sub continuousAt_const).pow k).mul
      (hG'.mul (continuousAt_const.add hN'))
  have h0' : branchNodes x 0 = 0 := by funext i; simp [branchNodes]
  simpa only [h0,h0'] using HH.tendsto

theorem exact_physical_compressed_mark_limit {n : ℕ} (hn : 0 < n) (x p : Fin (n+1) → ℝ)
    (hx : Function.Injective x) (ρ : ℝ) (hρ : 0 < ρ) (hR : ρ^(n+1) = (Nat.factorial (n+1) : ℝ))
    (hp : p 0 = 1)
    (hP : ∀ j : Fin n, plusCoefficient (shiftedCollision p) (j.val+1) =
      ((n+1).choose (j.val+1) : ℝ)*ρ^(j.val+1)) :
    ∃ d : ℝ → Fin (n+1) → ℝ,
      (∀ᶠ δ : ℝ in 𝓝[>] 0, (∀ i, 0 < d δ i) ∧
        (diagonal (d δ)*physicalK (compressedNodes x δ)).charpoly = (X-1)^(n+1)) ∧
      Tendsto (fun δ => ∑ i, ((physicalShifted (compressedNodes x δ) (d δ))^n *ᵥ d δ) i)
        (𝓝[>] 0) (𝓝 (shiftedMark 0 p ρ n/ρ^(n+1))) := by
  obtain ⟨g,hg0,hg,hEq⟩ := actual_euler_branch x p ρ hp hP
  let d (δ : ℝ) := scaledNodalWeights (branchNodes x δ) (g δ) ρ
  have hPos (i : Fin (n+1)) : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < (coeffPolynomial (g δ)).eval (branchNodes x δ i) := by
    have H : ContinuousAt (fun δ => (coeffPolynomial (g δ)).eval (branchNodes x δ i)) 0 := by
      apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ω)
      simp only [coeffPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_monomial]
      apply ContDiffAt.sum
      intro j _
      apply ((contDiff_apply ℝ ℝ j).contDiffAt.comp 0 hg).mul
      exact (contDiffAt_id.mul contDiffAt_const).pow j.val
    have h0 : branchNodes x 0 i = 0 := by simp [branchNodes]
    have H' := H.tendsto
    rw [hg0,h0,coeffPolynomial_at_zero,hp] at H'
    exact H'.eventually (eventually_gt_nhds one_pos)
  have hY : ∀ᶠ δ : ℝ in 𝓝[>] 0, Function.Injective (branchNodes x δ) := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ)] with δ hd
    intro i j hij
    exact hx (mul_left_cancel₀ (ne_of_gt hd) hij)
  have hC := (compressedNodes_positive x).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hX (δ : ℝ) : shiftToOne (branchNodes x δ) = compressedNodes x δ := rfl
  refine ⟨d,?_,?_⟩
  · have hgp : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), ∀ i, 0<(coeffPolynomial (g δ)).eval (branchNodes x δ i) :=
      eventually_all.mpr hPos
    filter_upwards [hY,hC,hEq.filter_mono nhdsWithin_le_nhds,hgp.filter_mono nhdsWithin_le_nhds]
      with δ hy hc he hgp
    have HC : ∀ i, 0 < shiftToOne (branchNodes x δ) i := by rw [hX]; exact hc
    refine ⟨fun i => div_pos (mul_pos (HC i) (hgp i)) hρ,?_⟩
    rw [← hX]
    exact polynomial_chart_unity_spectrum hn _ _ ρ hy hρ hR (fun i => (HC i).ne') he.1 he.2
  · have H := ((euler_mark_continuousAt x p g hg0 hg ρ n).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).div_const (ρ^(n+1))
    refine H.congr' ?_
    filter_upwards [hY,hC] with δ hy hc
    have H' := physical_mark_eq_shiftedMark (by omega) (branchNodes x δ) (g δ) ρ hy hρ.ne'
      (fun i => (hc i).ne') n
    rw [hX] at H'
    rw [← H',mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hρ.ne')]

#print axioms IE28.exact_physical_compressed_mark_limit

end
end IE28
