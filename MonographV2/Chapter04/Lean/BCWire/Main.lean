module

public import BCWire.Cone

/-! PAIR-CHARTS. The common-target sphere maximum for the three original real circuits, and its precise zero criterion. -/
@[expose] public section
namespace MultiplicationBudget.BCWire
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open AScalar BCScalar

open Metric

def unitShell := sphere (0 : Coefficients) 1

lemma unit_scale {y : Coefficients} (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ unitShell := by
  rw [unitShell,mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma shell_nonempty : unitShell.Nonempty := by
  obtain ⟨y,hy⟩ := exists_ne (0 : Coefficients)
  exact ⟨_,unit_scale hy⟩

theorem unit_dense_iff : Dense unionImage ↔ ∀ y ∈ unitShell, game y = 0 := by
  refine ⟨fun hd y _ => dense_iff.mp hd y,?_⟩
  intro h y
  by_cases he : y = 0
  · rw [he]; exact MultiplicationBudget.BCWire.zero_mem
  have hh := h _ (unit_scale he)
  rw [←competition,infDist_closure,←mem_closure_iff_infDist_zero nonempty_union] at hh
  have hv := closure_scale hh (norm_ne_zero_iff.mpr he)
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr he)] at hv

theorem sphere_maximum :
    ∃ y ∈ unitShell, (∀ x ∈ unitShell, game x ≤ game y) ∧
      (∀ x ∈ unitShell, infDist x (closure unionImage) ≤ game y) ∧
      (Dense unionImage ↔ game y = 0) := by
  obtain ⟨y,hy,h⟩ := (isCompact_sphere (0 : Coefficients) 1).exists_isMaxOn
    shell_nonempty continuous_game.continuousOn
  refine ⟨y,hy,fun _ hx => h hx,fun x hx => (competition x).trans_le (h hx),
    fun hd => dense_iff.mp hd y,?_⟩
  intro hz
  apply unit_dense_iff.mpr
  intro x hx
  have hn : 0 ≤ game x := by rw [←competition];exact infDist_nonneg
  exact le_antisymm ((h hx).trans_eq hz) hn

end
end MultiplicationBudget.BCWire
