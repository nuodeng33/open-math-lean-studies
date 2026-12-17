module

public import O5QuarticCompactBounds
public import MAISSelectionFaceProjection

@[expose] public section

/-! The pointwise projection step of O5 Eq. (9), with only the true
quartic value/deviation and measured angular speed as inputs. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.SelectionAngularVelocity MAIS.SelectionFaceProjection MAIS.O5ExponentialAngular

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem quartic_projection_estimate (ℓ : F → ℝ) (B : E →L[ℝ] E →L[ℝ] F)
    (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (eigenvalue Mq Mv Me : ℝ) (hMq : 0 ≤ Mq) (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me) :
    let P := quarticPullback ℓ B
    let K := eigenspace A eigenvalue
    ∃ r > 0, ∃ C ≥ 0, ∀ (x w : E) (s H : ℝ), ‖x‖ = 1 → 0 < s → s ≤ 1 → s < r →
      ‖w‖ ≤ s → |ray A x-eigenvalue| ≤ Mq*s^2 → |H-P x| ≤ Mv*s →
      ‖w-(2:ℝ) • (A x-ray A x • x)+s • tangentProjector x (gradient P x)‖ ≤ Me*s^2 →
      let y := normalizedProjection K x
      y ∈ K ∧ ‖y‖ = 1 ∧ ‖x-y‖ ≤ C*s ∧
      |H-P y| ≤ C*s ∧
      ‖(tangentSpace K y).starProjection (gradient P y)‖ ≤ ‖w‖/s+C*s := by
  dsimp only
  let P := quarticPullback ℓ B
  let K := eigenspace A eigenvalue
  obtain ⟨a,ha,L,hL,hAbs,hLips⟩ := quartic_compact_value_grad_bounds ℓ B
  obtain ⟨d,hd,hgap⟩ := orthogonal_gap A eigenvalue
  let M := (1+a+Me)/2+Mq
  have hM : 0 < M := by dsimp [M]; linarith
  let R := M/d
  have hR : 0 < R := div_pos hM hd
  let C := 2*R + Mv+2*a*R + Me+2*L*R
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨R⁻¹,inv_pos.mpr hR,C,hC,?_⟩
  intro x w s H hx hs hs1 hr hw hq hV hE
  let q := ray A x
  let e := w-(2:ℝ) • (A x-q • x)+s • tangentProjector x (gradient P x)
  let y := normalizedProjection K x
  have hEq : w = (2:ℝ) • (A x-q • x)-s • tangentProjector x (gradient P x)+e := by
    unfold e; abel
  have hT : ‖tangentProjector x (gradient P x)‖ ≤ a :=
    (tangentProjector_norm_le hx _).trans (hAbs x hx.le)
  have hmul : ‖(2:ℝ) • (A x-q • x)‖ ≤ s+s*a+Me*s^2 := by
    rw [show (2:ℝ) • (A x-q • x) = w+s • tangentProjector x (gradient P x)-e by
      rw [hEq]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (add_le_add (add_le_add hw (by
        rw [norm_smul,Real.norm_of_nonneg hs.le]
        exact mul_le_mul_of_nonneg_left hT hs.le)) hE))
  have h1 : 2*‖A x-q • x‖ ≤ (1+a+Me)*s := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at hmul
    nlinarith only [hmul,mul_le_mul_of_nonneg_left hs1 (mul_nonneg hMe hs.le)]
  have h2 : ‖A x-eigenvalue • x‖ ≤ M*s := by
    rw [show A x-eigenvalue • x = (A x-q • x)+(q-eigenvalue) • x by rw [sub_smul]; abel]
    calc
      _ ≤ ‖A x-q • x‖ + ‖(q-eigenvalue) • x‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs,hx,mul_one]
        dsimp only [M]
        nlinarith only [h1,hq,mul_le_mul_of_nonneg_left hs1 (mul_nonneg hMq hs.le)]
  have hsub := projection_residual_bound A eigenvalue x hd hgap
  have hclos : ‖x-K.starProjection x‖ ≤ R*s := by
    exact hsub.trans ((div_le_div_of_nonneg_right h2 hd.le).trans_eq (by dsimp [R]; ring))
  have hRs : R * s < 1 := by
    have h := (lt_div_iff₀ hR).mp (show s < 1/R from by simpa [one_div] using hr)
    simpa only [mul_comm] using h
  obtain ⟨hy,hy1,hdist⟩ := normalizedProjection_close K hx (hclos.trans_lt hRs)
  have hxy : ‖x-y‖ ≤ 2*(R*s) := hdist.trans (mul_le_mul_of_nonneg_left hclos (by norm_num))
  obtain ⟨hPV,hPG⟩ := hLips x y hx.le hy1.le
  have hPV' : |H-P y| ≤ (Mv+2*a*R)*s := by
    have hval : |P x-P y| ≤ a*‖y-x‖ := by
      rw [abs_sub_comm (P x) (P y)]
      exact hPV
    have hh := (abs_sub_le H (P x) (P y)).trans (add_le_add hV hval)
    have hxy' : ‖y-x‖ ≤ 2*(R*s) := (norm_sub_rev y x).trans_le hxy
    nlinarith only [hh,mul_le_mul_of_nonneg_left hxy' ha]
  have hPg' : ‖gradient P y-gradient P x‖ ≤ L*‖x-y‖ := by
    rw [norm_sub_rev x y]
    exact hPG
  have hProj := projected_gradient_bound A hA eigenvalue q (gradient P) hx hs hL hRs hclos
    (show w = (2:ℝ) • (A x-q • x)-s • (gradient P x-inner ℝ x (gradient P x) • x)+e by
      rw [← real_inner_comm x (gradient P x),← tangentProjector_apply]
      exact hEq) hE hPg'
  have hCR : 2*R ≤ C := by dsimp [C]; nlinarith only [hMv,hMe,mul_nonneg ha hR.le,mul_nonneg hL hR.le]
  have hCV : Mv+2*a*R ≤ C := by dsimp [C]; nlinarith only [hR.le,hMe,mul_nonneg hL hR.le]
  have hCG : Me+2*L*R ≤ C := by dsimp [C]; nlinarith only [hR.le,hMv,mul_nonneg ha hR.le]
  exact ⟨hy,hy1,hxy.trans ((by ring : 2*(R*s) = (2*R)*s).trans_le
    (mul_le_mul_of_nonneg_right hCR hs.le)),hPV'.trans (mul_le_mul_of_nonneg_right hCV hs.le),
    hProj.trans (add_le_add_right (mul_le_mul_of_nonneg_right hCG hs.le) _)⟩

#print axioms quartic_projection_estimate
end
end MAIS.O5ResonantTaylor
