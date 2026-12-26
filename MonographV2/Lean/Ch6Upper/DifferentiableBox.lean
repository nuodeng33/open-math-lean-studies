import Ch6Upper.BoxAnalyticInverse

/-! An inverse for one target on a closed maximum-norm box.
Differentiability on the ball suffices for the contraction estimate. -/
namespace Ch6Upper.BoxInverse
open Metric Set
noncomputable section

theorem differentiable_box_inverse {n : ℕ}
    (F : VecN n → VecN n) (P : VecN n →L[ℝ] VecN n) (z y : VecN n)
    {δ η : ℝ} (heta : η < 1)
    (hdiff : ∀ u : VecN n, ‖u - z‖ ≤ δ → DifferentiableAt ℝ F u)
    (hdef : ∀ u : VecN n, ‖u - z‖ ≤ δ →
      ‖ContinuousLinearMap.id ℝ (VecN n) - P.comp (fderiv ℝ F u)‖ ≤ η)
    (hres : ‖P (F z - y)‖ < (1 - η) * δ) :
    ∃ u, ‖u - z‖ < δ ∧ F u = y ∧
      (∀ v, ‖v - z‖ ≤ δ → F v = y → v = u) ∧ Function.Bijective (fderiv ℝ F u) := by
  have hδ : 0 < δ := by
    have hp : 0 < (1 - η) * δ := (norm_nonneg _).trans_lt hres
    exact pos_of_mul_pos_right hp (sub_nonneg.mpr heta.le)
  have hc := hdef z (by simpa using hδ.le)
  have hη : 0 ≤ η := (norm_nonneg _).trans hc
  have inj := preconditioner_injective_of_defect_lt_one heta hc
  let B := Metric.closedBall z δ
  let T : VecN n → VecN n := fun u => u - P (F u - y)
  have mem (u : VecN n) : u ∈ B ↔ ‖u - z‖ ≤ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hT (u : VecN n) (hu : u ∈ B) :
      HasFDerivAt T (ContinuousLinearMap.id ℝ (VecN n) - P.comp (fderiv ℝ F u)) u := by
    have h : HasFDerivAt (fun v => F v - y) (fderiv ℝ F u) u := by
      simpa using (hdiff u ((mem u).mp hu)).hasFDerivAt.sub (hasFDerivAt_const y u)
    exact (hasFDerivAt_id u).sub (P.hasFDerivAt.comp u h)
  have lip : ∀ x ∈ B, ∀ w ∈ B, ‖T w - T x‖ ≤ η * ‖w - x‖ := by
    intro x hx w hw
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun u hu => (hT u hu).differentiableAt)
      (fun u hu => by rw [(hT u hu).fderiv]; exact hdef u ((mem u).mp hu))
      (convex_closedBall z δ) hx hw
  have hz : z ∈ B := Metric.mem_closedBall_self hδ.le
  have strict (x : VecN n) (hx : x ∈ B) : ‖T x - z‖ < δ := by
    have htz : ‖T z - z‖ = ‖P (F z - y)‖ := by
      rw [show T z - z = -P (F z - y) by dsimp [T]; abel, norm_neg]
    have hstep := (lip z hz x hx).trans (mul_le_mul_of_nonneg_left ((mem x).mp hx) hη)
    have htriangle : ‖T x - z‖ ≤ ‖T x - T z‖ + ‖T z - z‖ :=
      by simpa only [dist_eq_norm] using dist_triangle (T x) (T z) z
    linarith
  have hm : Set.MapsTo T B B := fun x hx => (mem _).mpr (strict x hx).le
  let ratio : NNReal := ⟨η,hη⟩
  have hcontract : ContractingWith ratio (hm.restrict T B B) := by
    refine ⟨heta, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨x,hx⟩ ⟨w,hw⟩
    change ‖T x - T w‖ ≤ η * ‖x - w‖
    exact lip w hw x hx
  obtain ⟨u,hu,hfix,-,-⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hcontract hz (edist_ne_top _ _)
  have he : T u = u := hfix
  have hit : F u = y := by
    have hzero : P (F u - y) = 0 := sub_eq_self.mp he
    exact sub_eq_zero.mp (inj (hzero.trans (map_zero P).symm))
  refine ⟨u, ?_, hit, ?_, linear_bijective_of_defect_lt_one heta (hdef u ((mem u).mp hu))⟩
  · simpa only [he] using strict u hu
  · intro v hv hvy
    have hve : T v = v := by simp [T, hvy]
    have bound := lip u hu v ((mem v).mpr hv)
    rw [he, hve] at bound
    have hnorm : ‖v-u‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Lemma 6.4 in row-sum coordinates. The residual inequality forces
the radius to be positive. No analyticity assumption is used. -/
theorem published_fixed_inverse {n : ℕ}
    (F : VecN n → VecN n) (A : Matrix (Fin n) (Fin n) ℝ) (z y : VecN n)
    {δ η : ℝ} (hη : 0 ≤ η) (heta : η < 1)
    (hdiff : ∀ u : VecN n, ‖u - z‖ ≤ δ → DifferentiableAt ℝ F u)
    (hrows : ∀ u : VecN n, ‖u - z‖ ≤ δ → ∀ i : Fin n,
      ∑ j : Fin n, |((ContinuousLinearMap.id ℝ (VecN n) -
        (clmOfMatrix A).comp (fderiv ℝ F u)) (Pi.single j 1)) i| ≤ η)
    (hres : ‖clmOfMatrix A (F z - y)‖ < (1 - η) * δ) :
    ∃ u, ‖u - z‖ < δ ∧ F u = y ∧
      (∀ v, ‖v - z‖ ≤ δ → F v = y → v = u) ∧ Function.Bijective (fderiv ℝ F u) :=
  differentiable_box_inverse F (clmOfMatrix A) z y heta hdiff
    (fun u hu => opNorm_le_of_row_sum_le _ hη (hrows u hu)) hres

#print axioms differentiable_box_inverse
#print axioms published_fixed_inverse
end
end Ch6Upper.BoxInverse
