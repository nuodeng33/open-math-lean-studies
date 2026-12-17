module

public import MAISBalancedMinimum

@[expose] public section

/-! Quantitative scale of the balanced optimum used by Theorem 8. -/
open Set Filter
open scoped Topology
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section
variable {s a : ℝ}

theorem value_upper (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hk : K s a = 0) : B₂ s a ≤ (1-s)^2 / 3 := by
  have hu := (balanced_opt hs hs' ha hk zero_le_one 0 0).1
  unfold balanced at hu
  rw [opposite _ _ zero_le_one,
      show (fun x y : ℝ => (x-relu (1*(x-y)+0))^2+(y-relu (1*(y-x)+0))^2) =
        scaledLoss 1 by funext x y; simp [scaledLoss], scaled_pair_expectation _ _ zero_le_one] at hu
  linarith

set_option maxHeartbeats 2400000 in
theorem value_lower (hs : 1/2 ≤ s) (hs' : s < 1) (ha : a ∈ Icc (0:ℝ) 1) :
    (1-s)^2 / 3 - (1-s)^3 ≤ B₂ s a := by
  have hq := sub_pos.mpr hs'
  have h₀ := ha.1
  have hH := H_pos (by linarith : 0 < s) hs' ha
  unfold B₂
  rw [le_sub_comm, div_le_iff₀ hH, ← sub_nonneg]
  let z := 1-a
  let r := 2*(1-s)
  let e := 2*s-1
  have hz : 0 ≤ z := sub_nonneg.mpr ha.2
  have hr : 0 < r := by unfold r; positivity
  have he : 0 ≤ e := by unfold e; linarith
  have heq : (2*(1-s)/3-((1-s)^2/3-(1-s)^3))*H s a-2*C s a^2 =
    (1-s)^2*(a-(1-s))^2/12 + (1-s)/2304*(
      r^4*(35*z^8 + 512*a*z^7 + 3056*a^2*z^6 + 9680*a^3*z^5 + 18096*a^4*z^4 + 20752*a^5*z^3 + 14384*a^6*z^2 + 5536*a^7*z + 908*a^8) +
      r^3*e*(71*z^8 + 912*a*z^7 + 6696*a^2*z^6 + 25424*a^3*z^5 + 53836*a^4*z^4 + 67040*a^5*z^3 + 49040*a^6*z^2 + 19552*a^7*z + 3284*a^8) +
      r^2*e^2*(16*a*z^7 + 4816*a^2*z^6 + 29104*a^3*z^5 + 73968*a^4*z^4 + 100544*a^5*z^3 + 76960*a^6*z^2 + 31424*a^7*z + 5344*a^8) +
      r*e^3*(4320*a^2*z^6 + 26176*a^3*z^5 + 66080*a^4*z^4 + 88960*a^5*z^3 + 67360*a^6*z^2 + 27200*a^7*z + 4576*a^8) +
      e^4*(1536*a^2)) := by
    unfold H C variance r z e
    ring
  simp only [Nat.cast_ofNat]
  rw [heq]
  positivity

#print axioms value_lower
#print axioms value_upper

def optRoot (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then sInf {a : ℝ | a ∈ Ioo (0:ℝ) 1 ∧ K s a = 0} else 0

/-- The proof-independent expression equals the original unique-root choice on its exact guard. -/
theorem optRoot_eq_original_choice (s : ℝ) :
    optRoot s = if h : 0 < s ∧ s < 1 then (unique_root h.1 h.2).exists.choose else 0 := by
  by_cases h : 0 < s ∧ s < 1
  · rw [optRoot, if_pos h, dif_pos h]
    obtain ⟨a, ha, hu⟩ := unique_root h.1 h.2
    have hset : {r : ℝ | r ∈ Ioo (0:ℝ) 1 ∧ K s r = 0} = {a} := by
      ext r
      change (r ∈ Ioo (0:ℝ) 1 ∧ K s r = 0) ↔ r = a
      exact ⟨hu r, fun h' => h' ▸ ha⟩
    rw [hset, csInf_singleton]
    exact (hu _ (unique_root h.1 h.2).exists.choose_spec).symm
  · rw [optRoot, if_neg h, dif_neg h]

theorem optRoot_spec (hs : 0 < s) (hs' : s < 1) : optRoot s ∈ Ioo (0:ℝ) 1 ∧ K s (optRoot s) = 0 := by
  rw [optRoot_eq_original_choice, dif_pos ⟨hs,hs'⟩]
  exact (unique_root hs hs').exists.choose_spec

theorem opt_scaled_limit :
    Tendsto (fun s => B₂ s (optRoot s)/(1-s)^2) (𝓝[<] (1:ℝ)) (𝓝 (1/3)) := by
  have hlo : Tendsto (fun s : ℝ => 1/3-(1-s)) (𝓝[<] (1:ℝ)) (𝓝 (1/3)) := by
    simpa using (show Continuous (fun s : ℝ => 1/3-(1-s)) by fun_prop).continuousWithinAt
      (x := 1) (s := Iio (1:ℝ)) |>.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with s hs' hs
    have h₁ := mem_Iio.mp hs'
    have h₂ : 1/2 < s := mem_Ioi.mp hs
    have hu := (optRoot_spec (by linarith : 0 < s) h₁).1
    rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h₁))]
    linarith [value_lower h₂.le h₁ (Ioo_subset_Icc_self hu)]
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs' hs
    have h₁ := mem_Iio.mp hs'
    have h₂ : 0 < s := mem_Ioi.mp hs
    obtain ⟨ha,hk⟩ := optRoot_spec h₂ h₁
    rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr h₁))]
    linarith [value_upper h₂ h₁ ha hk]

#print axioms opt_scaled_limit

end
end MAIS.AlignmentFrontier.Tied.Pair
