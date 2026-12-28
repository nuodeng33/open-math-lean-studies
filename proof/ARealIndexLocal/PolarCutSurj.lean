module

public import ARealIndexLocal.PolarCut
public import ARealIndexLocal.BoundaryCut

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set
noncomputable section

theorem polar_open_cut_repr (q : ℝ × ℝ) (θ : ℝ) (hq : 0<rad2 q)
    (hseam : ∀ r>0, polar r θ≠q) :
    ∃ a ∈ Ioo θ (θ+2*Real.pi), polar (rad2 q) a=q := by
  have hne : q≠0 := by intro hz; simp [hz,rad2] at hq
  obtain ⟨r,hr,φ,hqφ⟩ := vector_polar q hne
  have hq' : polar r φ=q := hqφ.symm
  have hr' : rad2 q=r := by rw [←hq',polar_rad _ _ hr.le]
  let t := (φ-θ)/(2*Real.pi)
  let a := θ+2*Real.pi*Int.fract t
  have hperiod : 0<2*Real.pi := by positivity
  have hlt : θ≤a ∧ a<θ+2*Real.pi := by
    unfold a
    exact ⟨le_add_of_nonneg_right (mul_nonneg hperiod.le (Int.fract_nonneg t)),
      by linarith [mul_lt_mul_of_pos_left (Int.fract_lt_one t) hperiod]⟩
  have he : a=φ-(⌊t⌋:ℝ)*(2*Real.pi) := by
    unfold a t Int.fract
    field_simp [Real.pi_ne_zero]
    ring
  have ha : polar r a=q := by
    rw [he,(polar_periodic r).sub_int_mul_eq]
    exact hq'
  have hane : a≠θ := by
    intro hz
    exact hseam r hr (hz ▸ ha)
  exact ⟨a,⟨lt_of_le_of_ne hlt.1 hane.symm,hlt.2⟩,hr'.symm ▸ ha⟩

end
end MultiplicationBudget.ARealIndexLocal
