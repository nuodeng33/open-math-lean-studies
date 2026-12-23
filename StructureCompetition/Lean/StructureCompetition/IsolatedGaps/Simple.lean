module

public import StructureCompetition.IsolatedGaps.Repeated

/-! At least one magnitude gives a simple root for each slope sign, with no assumption on the high block. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {u v w α μ ν s R β : ℝ} {Y : ℝ[X]}

theorem simple_root (ha : Signed α) (hm : Signed μ) (hv : Signed ν)
    (hs : 0 < s) (hu : 3*s^53 < ν * nominal u v w α μ s) :
    ∃ r, Magnitude r ∧ ∃ t ≥ s, defect u v w α μ (ν*r) t = 0 ∧
      derivative53 v w α μ (ν*r) t ≠ 0 := by
  obtain ⟨x,hx,ex⟩ := find_root ha hm hv hs hu (r := 1) (.inl rfl)
  obtain ⟨y,hy,ey⟩ := find_root ha hm hv hs hu (r := 2) (.inr (.inl rfl))
  obtain ⟨t,ht,et⟩ := find_root ha hm hv hs hu (r := 3) (.inr (.inr rfl))
  by_contra! hh
  have h₁ := repeated_test ex (hh 1 (.inl rfl) x hx ex)
  have h₂ := repeated_test ey (hh 2 (.inr (.inl rfl)) y hy ey)
  have h₃ := repeated_test et (hh 3 (.inr (.inr rfl)) t ht et)
  have hxy := distinct_root hv (hs.trans_le hx) (by norm_num : (1:ℝ) ≠ 2) ex ey
  have hxt := distinct_root hv (hs.trans_le hx) (by norm_num : (1:ℝ) ≠ 3) ex et
  have hyt := distinct_root hv (hs.trans_le hy) (by norm_num : (2:ℝ) ≠ 3) ey et
  obtain ⟨a,b,c⟩ := quadratic_three h₁ h₂ h₃ hxy hxt hyt
  have eu : u = 0 := by linarith
  have ev := (mul_eq_zero.mp b).resolve_left (mul_ne_zero (by norm_num) ha.ne_zero)
  have ew := (mul_eq_zero.mp c).resolve_left (mul_ne_zero (by norm_num) hm.ne_zero)
  rw [nominal,eu,ev,ew,mul_zero,mul_zero,sub_zero,sub_zero,mul_zero] at hu
  exact (by positivity : 0 < 3*s^53).asymm hu

def RegularMove (β : ℝ) (Y : ℝ[X]) (α : ℝ) :=
  ∃ μ ν r t, Signed μ ∧ Signed ν ∧ Magnitude r ∧ 0 < t ∧ |β| < t^3 ∧
    FamilyEquation Y α μ (ν*r) t ∧
    derivative53 (Y.coeff 4) (Y.coeff 5) α μ (ν*r) t ≠ 0

theorem far_moves (ha : Signed α) (hr : 0 < R) (hβ : |β| < (R/4)^3)
    (hy : R^53 ≤ |Y.coeff 3| ∨ R^52 ≤ |Y.coeff 4| ∨ R^51 ≤ |Y.coeff 5|) :
    RegularMove β Y α := by
  obtain ⟨s,hs,he⟩ := good_scale ha hr hy
  have hl : R/4 ≤ s := by rcases hs with rfl|rfl <;> linarith
  have hp := (by positivity : 0 < R/4).trans_le hl
  obtain ⟨μ,ν,hm,hv,hu⟩ := choose_signs (Y.coeff 3) (Y.coeff 4) (Y.coeff 5) α s
  obtain ⟨r,hg,t,ht,hf,hd⟩ := simple_root ha hm hv hp (he.trans_eq hu.symm)
  exact ⟨μ,ν,r,t,hm,hv,hg,hp.trans_le ht,hβ.trans_le
    (pow_le_pow_left₀ (by positivity) (hl.trans ht) _),hf,hd⟩

theorem RegularMove.moves (h : RegularMove β Y α) (ha : Signed α) : Moves β Y := by
  obtain ⟨μ,ν,r,t,hm,hv,hg,ht,hβ,hf,_⟩ := h
  exact ⟨α,μ,ν,r,t,ha,hm,hv,hg,ht,hβ,hf⟩

end

end StructureCompetition.IsolatedGaps
