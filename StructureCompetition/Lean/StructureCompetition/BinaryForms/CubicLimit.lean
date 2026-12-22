module

public import StructureCompetition.BinaryForms.CubicTests

/-! An explicit cubic upper bound for every perturbation in the Bombieri ball around the diagonal cubic. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {P : ℝ[X]} {δ : ℝ}

theorem diagonal_energy_limit (hd : 0≤δ) (hu : δ≤1)
    (h : bombieri 3 (P-diagonalCubic)≤δ) :
    energy 3 P≤2*spectral 3 P^2+102*δ^3 := by
  obtain ⟨ha,hx,hy,hb⟩ := cubic_near hd h
  have hs := spectral_nonneg 3 P
  have hv : spectral 3 P≤1+δ := by
    have he := (abs_le.mp ((spectral_distance _ _ _).trans h)).2
    rw [diagonal_pair.normal.2.1] at he
    linarith only [he]
  have ha' : |P.coeff 0|≤2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hb' : |P.coeff 3|≤2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ := cubic_first_test P (P.coeff 1/3)
  have h₂ := cubic_second_test P (P.coeff 2/3)
  rw [mul_assoc 3 (P.coeff 1/3),←sq] at h₁
  rw [mul_assoc 3 (P.coeff 2/3),←sq] at h₂
  rw [cubic_coeff_energy]
  linarith only [cubic_probe hx hy hb' ha hs hv hu h₁,cubic_probe hy hx ha' hb hs hv hu h₂]

theorem diagonal_upper (hp : Form 3 P) (hn : P≠0) (hd : 0≤δ) (hu : δ≤1/2)
    (h : bombieri 3 (P-diagonalCubic)≤δ) :
    ratio 3 diagonalCubic-ratio 3 P≤408*δ^3 := by
  have he : 1/4≤energy 3 P := by
    have h₁ := (abs_le.mp ((spectral_distance _ _ _).trans h)).1
    rw [diagonal_pair.normal.2.1] at h₁
    have hv : 1/2≤bombieri 3 P := by linarith only [h₁,hu,spectral_le_bombieri 3 P]
    rw [←bombieri_sq]
    exact (by norm_num : (1:ℝ)/4=(1/2)^2).trans_le (pow_le_pow_left₀ (by norm_num) hv 2)
  have hr : ratio 3 diagonalCubic^2=1/2 := by
    rw [ratio_sq,diagonal_pair.normal.2.1,diagonal_pair.normal.2.2,one_pow]
  have hg : ratio 3 diagonalCubic^2-ratio 3 P^2≤204*δ^3 := by
    rw [hr,ratio_sq,sub_le_comm,le_div_iff₀ (energy_pos hp hn)]
    linarith only [diagonal_energy_limit hd (hu.trans (by norm_num)) h,
      mul_le_mul_of_nonneg_left he (pow_nonneg hd 3)]
  rcases le_total (ratio 3 diagonalCubic) (ratio 3 P) with ht|ht
  · exact (sub_nonpos.mpr ht).trans (by positivity)
  have hs : 1/2≤ratio 3 diagonalCubic := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2)
      (ratio_pos diagonal_pair.normal.1 (spectral_unit_ne diagonal_pair.normal.2.1)).le).mp
    rw [hr]
    norm_num
  have hh := hs.trans (le_add_of_nonneg_right (ratio_pos hp hn).le)
  linarith only [hg,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht)]

theorem diagonal_limit : ImprovementLimit 3 diagonalCubic 3 := by
  refine ⟨408,by norm_num,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with δ hδ P hp hn h
  exact diagonal_upper hp hn hδ.1.le hδ.2 h

end
end StructureCompetition.BinaryForms
