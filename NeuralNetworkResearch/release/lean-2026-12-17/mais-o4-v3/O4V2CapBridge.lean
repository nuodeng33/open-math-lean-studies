import O4V2CapMargin

/-! # The actual O4 frontier and the representative isolated by the pencil
Upper bound, nonzero-column and saturation conclusions are unconditional.
The reverse comparison is explicitly parameterized by the outstanding
three-variable `Margin`; it is NOT an unconditional value theorem. -/
open Set
namespace MAIS.O4.V2.Slice
noncomputable section
open SparseUniform O4FirstCap Rank Endpoint

def A (b : ℝ) := Pencil.C b ^ 2 / Pencil.H b

variable {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : Pencil.N b = 0)

include hb hn in
theorem first_value :
    P (1/4) (1/2) ≤ 1/4 - 3*A b ∧
    1/4 - 3*A b < (3947:ℝ)/171437 := by
  obtain ⟨⟨cl,_⟩,hl,_⟩ := Pencil.bracket hb hn
  have ch : 0 < Pencil.C b := by linarith only [cl]
  have hh : 0 < Pencil.H b := by linarith only [hl]
  have hp := div_pos ch hh
  have h := trial_upper hp.le b
  rw [Pencil.row hp hb] at h
  refine ⟨h.trans_eq ?_, ?_⟩
  · unfold A
    field_simp; ring
  · unfold A
    rw [← mul_div_assoc]
    exact (Pencil.envelope hb hn).2

/-- Every true minimizing network is represented on all three lines. -/
theorem optimal_geometry (W : W3) (d : X3) (h : optimum (1-1/4) (1/2) W d) :
    (∀ i, 2/5 < G W i i ∧ G W i i < 33/10) ∧
    ∀ i j, i ≠ j → 4*(G W i j)^2 = G W i i * G W j j := by
  obtain ⟨r,hr,hr',hz⟩ := Pencil.center
  have hm : r ∈ Icc (0:ℝ) (1/2) := ⟨by linarith,by linarith⟩
  obtain ⟨hu,ht⟩ := first_value hm hz
  have he : tiedRisk (1-1/4) W d = P (1/4) (1/2) := h.2
  have hh := diag_bounds (show tiedRisk (1-1/4) W d < 1/43 by linarith only [he,hu,ht])
  exact ⟨hh, saturated h.1 (fun i => by linarith only [(hh i).1])⟩

include hb hn in
theorem value_of_margin {κ : ℝ} (hp : 1/16 ≤ A b + 2*κ) (hk : κ ≤ 0)
    (hm : Margin (A b) κ) :
    P (1/4) (1/2) = 1/4 - 3 * Pencil.C b ^ 2 / Pencil.H b := by
  have ⟨hu,ht⟩ := first_value hb hn
  rw [mul_div_assoc]
  apply le_antisymm hu
  obtain ⟨W,d,hc,he⟩ := attainment 2 3 (by norm_num : (0:ℝ) ≤ 1-1/4)
    (by norm_num) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (comparison (by linarith only [ht]) (margin_to_row hp hk hm) W d hc).trans_eq he

#print axioms first_value
#print axioms optimal_geometry
#print axioms value_of_margin
end
end MAIS.O4.V2.Slice

