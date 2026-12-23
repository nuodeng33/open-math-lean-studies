module

public import StructureCompetition.IsolatedGaps.MoveTest

/-! Signed dilation invariance of every variable-slope readout condition. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {Y : ℝ[X]} {α μ ν r s a ε β : ℝ}

lemma scaled_terms (ha : a ≠ 0) (he : Signed ε) (hw : ε*a = |a|) :
    (α*ε)*(s/|a|) = α*s/a ∧
    (s/|a|)^2 = s^2/a^2 ∧
    (ν*ε*r)*(s/|a|)^53 = ν*r*s^53/a^53 := by
  have hq := slope_quotient ha hw
  refine ⟨?_,?_,?_⟩
  · calc
      _ = α*s*(ε/|a|) := by ring
      _ = _ := by rw [hq];ring
  · rw [div_pow,sq_abs]
  rw [div_pow,power53_sign he hw]
  have hi := he.ne_zero
  field_simp

lemma scaled_equation (ha : a ≠ 0) (he : Signed ε) (hw : ε*a = |a|)
    (h : FamilyEquation Y α μ (ν*r) s) :
    FamilyEquation (dilate 56 a Y) (α*ε) μ (ν*ε*r) (s/|a|) := by
  obtain ⟨h₁,h₂,h₃⟩ := scaled_terms (α := α) (s := s) (ν := ν) (r := r) ha he hw
  have hj : (dilate 56 a Y).coeff 3 = Y.coeff 3/a^53 :=
    dilate_row 56 ha Y (by decide : 53 ≤ 56)
  have hk : (dilate 56 a Y).coeff 4 = Y.coeff 4/a^52 :=
    dilate_row 56 ha Y (by decide : 52 ≤ 56)
  have hl : (dilate 56 a Y).coeff 5 = Y.coeff 5/a^51 :=
    dilate_row 56 ha Y (by decide : 51 ≤ 56)
  rw [FamilyEquation,defect,nominal,hj,hk,hl,h₁,h₂,h₃]
  unfold FamilyEquation defect nominal at h
  field_simp
  linear_combination h

theorem Moves.dilate (h : Moves β Y) (ha : a ≠ 0) :
    Moves (β/a^3) (IsolatedGaps.dilate 56 a Y) := by
  obtain ⟨α,μ,ν,r,s,hα,hμ,hν,hr,hs,ht,h⟩ := h
  obtain ⟨ε,he,hw⟩ := signed_value a
  exact ⟨α*ε,μ,ν*ε,r,s/|a|,signed_product hα he,hμ,signed_product hν he,hr,
    div_pos hs (abs_pos.mpr ha),by
      rw [abs_div,abs_pow,div_pow]
      exact div_lt_div_of_pos_right ht (pow_pos (abs_pos.mpr ha) _),
    scaled_equation ha he hw h⟩

end

end StructureCompetition.IsolatedGaps
