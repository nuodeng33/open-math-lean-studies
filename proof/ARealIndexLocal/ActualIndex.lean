module

public import ARealIndexLocal.ActualRingSum

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam AResultant.Generic Set Finset
open MultiplicationBudget.ARealIndex.Sphere
open scoped BigOperators
noncomputable section
variable (d : Input ℝ)

/-- Original real stationary Hessian indices on the same nonempty principal
    open used for the complex count22. Positive discriminant is a connected
    cylinder, negative discriminant two separate disk components distinguished
    by standardized X sign. -/
theorem actual_hessian_indices (hop : specialize d actualFullOpen≠0) :
    (0<d.disc →
      ∃ hfin : {p : ℝ × ℝ × ℝ | d.stationary p.1 p.2.1 p.2.2}.Finite,
        ∑ p∈hfin.toFinset, hessianSign d p = -4) ∧
    (d.disc<0 → ∀ sg : ℝ, sg^2=1 →
      ∃ hfin : (diskStationarySet d sg).Finite,
        ∑ p∈hfin.toFinset, hessianSign d p = -1) := by
  have hG := (actual_principal_conditions d _ hop).1
  have hden : 0<4*|d.T| := mul_pos (by norm_num) (abs_pos.mpr hG.t)
  exact ⟨fun hp => actual_ring_stationary_sum d hop (div_pos hp hden),
    fun hn sg hsg => actual_disk_stationary_sum d hop (div_neg_of_neg_of_pos hn hden) sg hsg⟩

theorem finite_sign_card_lower {ι : Type*} (s : Finset ι) (K : ι → ℤ)
    (h : ∀ i∈s, -1≤K i) : -(∑ i∈s, K i) ≤ (s.card:ℤ) := by
  have hsum : ∑ i∈s, (-1:ℤ)≤∑ i∈s,K i := Finset.sum_le_sum h
  simp at hsum
  linarith

theorem actual_hessian_card_lower (hop : specialize d actualFullOpen≠0) :
    (0<d.disc →
      ∃ hfin : {p : ℝ × ℝ × ℝ | d.stationary p.1 p.2.1 p.2.2}.Finite,
        4≤hfin.toFinset.card) ∧
    (d.disc<0 → ∀ sg : ℝ, sg^2=1 →
      ∃ hfin : (diskStationarySet d sg).Finite, 1≤hfin.toFinset.card) := by
  obtain ⟨Hpos,Hneg⟩ := actual_hessian_indices d hop
  constructor
  · intro hp
    obtain ⟨hf,hs⟩ := Hpos hp
    have H := finite_sign_card_lower hf.toFinset (hessianSign d) (fun p _=>by unfold hessianSign; split <;> norm_num)
    rw [hs] at H
    exact ⟨hf,by omega⟩
  · intro hp sg hsg
    obtain ⟨hf,hs⟩ := Hneg hp sg hsg
    have H := finite_sign_card_lower hf.toFinset (hessianSign d) (fun p _=>by unfold hessianSign; split <;> norm_num)
    rw [hs] at H
    exact ⟨hf,by omega⟩

end
end MultiplicationBudget.ARealIndexLocal
