module

public import StructureCompetition.BinaryForms.Rates

/-! An energy surplus on a nearby competitor yields a definite decrease in the unsquared ratio. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d q : ℕ} {P Q : ℝ[X]}

theorem ratio_upper (hp : Form d P) (hn : P≠0) : ratio d P≤1 :=
  (div_le_one (bombieri_pos hp hn)).mpr (spectral_le_bombieri _ _)

theorem squared_decrease {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hu : x≤1)
    (he : y^2≤x^2) : x^2-y^2≤2*(x-y) := by
  have h := (sq_le_sq₀ hy hx).mp he
  rw [sq_sub_sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h,hu]) (sub_nonneg.mpr h)

theorem EnergyGain.improves (h : EnergyGain d P q) (hp : Form d P) (hu : spectral d P=1) :
    Improves d P q := by
  obtain ⟨b,hb,h⟩ := h
  have hn := spectral_unit_ne hu
  have he := energy_pos hp hn
  have hc := bombieri_pos hp hn
  let M := bombieri d P+1
  have hm : 0<M := by unfold M;positivity
  refine ⟨b/(2*energy d P*M^2),by positivity,?_⟩
  filter_upwards [h,Ioc_mem_nhdsGT zero_lt_one] with δ hδ h₀
  obtain ⟨Q,hq,hd,hg⟩ := hδ
  have hpos := mul_pos hb (pow_pos h₀.1 q)
  have eq : 0<energy d Q := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) he.le) hpos) hg
  have hne := (energy_zero_iff hq).not.mp eq.ne'
  have hm' : energy d Q≤M^2 := by
    rw [←bombieri_sq]
    have hi := (abs_le.mp ((bombieri_distance hq hp).trans (hd.trans h₀.2))).2
    exact pow_le_pow_left₀ (bombieri_nonneg _ _) (by unfold M;linarith only [hi]) 2
  have hs : b*δ^q/(energy d P*energy d Q)≤ratio d P^2-ratio d Q^2 := by
    rw [ratio_sq,ratio_sq,hu,one_pow]
    field_simp
    linarith only [hg]
  have hv := squared_decrease (ratio_pos hp hn).le (ratio_pos hq hne).le
    (ratio_upper hp hn) (sub_nonneg.mp ((div_pos hpos (mul_pos he eq)).le.trans hs))
  refine ⟨Q,hq,hne,hd,?_⟩
  have hx := (div_le_div_of_nonneg_left hpos.le (mul_pos he eq)
    (mul_le_mul_of_nonneg_left hm' he.le)).trans (hs.trans hv)
  rw [div_le_iff₀ (by positivity)] at hx
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hx]

end
end StructureCompetition.BinaryForms
