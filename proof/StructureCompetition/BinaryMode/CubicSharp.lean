module

public import StructureCompetition.BinaryMode.StarBound

/-! The best possible improvement has exact cubic order at the diagonal tensor. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {T : Tensor 2 2} {δ : ℝ}

theorem diagonal_energy_bound (hd : 0≤δ) (h : δ≤1) (close : frobenius (T-diagonal)≤δ) :
    energy T ≤ 2*spectral T^2 + 50*δ^3 := by
  rw [stars_partition]
  linarith only [star_bound hd h close (show (0:Fin 2)≠1 by decide),
    star_bound hd h close (show (1:Fin 2)≠0 by decide)]

theorem diagonal_energy_lower (h : δ≤1/2) (close : frobenius (T-diagonal)≤δ) :
    1/4≤energy T := by
  have e := (entry_dist T diagonal 0 0 0).trans close
  rw [diagonal_entry,ite_eq_left ⟨rfl,rfl⟩] at e
  have ha := (le_abs_self _).trans (entry_bound T 0 0 0)
  have low : 1/2 ≤ spectral T := by linarith only [ha,h,(abs_le.mp e).1]
  exact (show 1/4=(1/2:ℝ)^2 by norm_num).trans_le
    ((pow_le_pow_left₀ (by norm_num) low 2).trans (spectral_sq_le_energy (by decide) _))

theorem diagonal_gain_bound (hd : 0≤δ) (h : δ≤1/2) (close : frobenius (T-diagonal)≤δ) :
    ratio diagonal - ratio T ≤ 200*δ^3 := by
  have e := diagonal_energy_lower h close
  have he : 0<energy T := by linarith only [e]
  have ht := (energy_zero_iff _).not.mp he.ne'
  have hg : ratio diagonal ^2-ratio T ^2 ≤ 100*δ^3 := by
    rw [diagonal_ratio,ratio_sq,sub_le_comm,le_div_iff₀ he]
    linarith only [diagonal_energy_bound hd (h.trans (by norm_num)) close,
      mul_le_mul_of_nonneg_left e (pow_nonneg hd 3)]
  have hr : 1/2 ≤ ratio diagonal := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (ratio_pos (by decide) diagonal_ne).le).mp
    rw [diagonal_ratio]
    norm_num
  by_cases hc : ratio diagonal ≤ ratio T
  · exact (sub_nonpos.mpr hc).trans (by positivity)
  have hsum : 1/2≤ratio diagonal+ratio T := hr.trans
    (le_add_of_nonneg_right (ratio_pos (by decide) ht).le)
  linarith only [hg,mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr (le_of_not_ge hc))]

/-- The witness for the lower bound lies on the same sphere. The upper bound
holds on the full closed Frobenius ball, with no symmetry restriction. -/
theorem exact_cubic_order :
    ∃ c δ₀ : ℝ, 0<c ∧ 0<δ₀ ∧ ∀ δ ∈ Set.Ioo (0:ℝ) δ₀,
      (∃ U : Tensor 2 2, U≠0 ∧ frobenius U=frobenius diagonal ∧
        frobenius (U-diagonal)≤δ ∧ c*δ^3 ≤ ratio diagonal-ratio U) ∧
      ∀ V : Tensor 2 2, frobenius (V-diagonal)≤δ → ratio diagonal-ratio V ≤ 200*δ^3 := by
  obtain ⟨c,r,hc,hr,q⟩ := cubic_descent (by decide) le_rfl diagonal_ne diagonal_nonglobal
  refine ⟨c,min r (1/2),hc,lt_min hr (by norm_num),fun d hd => ?_⟩
  have ha := lt_min_iff.mp hd.2
  obtain ⟨U,hu,he,hb,hg⟩ := q d ⟨hd.1,ha.1⟩
  exact ⟨⟨U,hu,he,hb,by linarith only [hg]⟩,fun _ => diagonal_gain_bound hd.1.le ha.2.le⟩

end
end StructureCompetition.BinaryMode
