module

public import PairBSmooth.Visible

/-! PAIR-CHARTS. Large residuals are controlled using compactness and the true zero program. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB PairBReal PairPrefix PairBBound PairLaurent Metric

variable {u : Ordinary} {G D : ℝ[X]} {K : Set Ordinary}

lemma jB_norm (u : Ordinary) : jB u ≤ ‖encode u‖ := by
  have h : (0 : Ordinary) ∈ joint 20 12 Pair :=
    ⟨0,0,⟨_,Grow.start.pad (by decide),Submodule.zero_mem _,Submodule.zero_mem _⟩,
      by simp,by simp,by apply Prod.ext <;> funext i <;> simp [vec]⟩
  simpa using jB_le (u := u) 0 (subset_closure h)

theorem upper_of_projection (hK : IsCompact K) (hs : ∀ u ∈ K, slice u)
    (project : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ K, Real.sqrt (eta u) ≤ 1 →
      ∃ z, criterion z ∧ dist z (dataB u) ≤ C*Real.sqrt (eta u)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, jB u ≤ c*Real.sqrt (eta u) := by
  obtain ⟨L,hL,h⟩ := transfer_cost hK hs
  obtain ⟨C,hC,hc⟩ := project
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn encode.continuous.continuousOn
  let B := max 1 M
  let A := max 1 C
  let c := max (B*A) (L*(1+C))
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have ha : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨c,(mul_pos hb ha).trans_le (le_max_left ..),?_⟩
  intro u hu
  let δ := Real.sqrt (eta u)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hL' : L*(1+C) ≤ c := le_max_right ..
  by_cases hm : A*δ ≤ 1
  · have hk : δ ≤ 1 := (le_mul_of_one_le_left hδ (le_max_left ..)).trans hm
    obtain ⟨z,hz,hd⟩ := hc u hu hk
    have ht : dist z (dataB u) ≤ 1 :=
      hd.trans ((mul_le_mul_of_nonneg_right (le_max_right ..) hδ).trans hm)
    refine (h u hu z hz ht).trans ?_
    have he : eta u ≤ δ := by
      rw [←Real.sq_sqrt (error_nonneg u)]
      rw [sq]
      exact mul_le_of_le_one_right hδ hk
    refine (mul_le_mul_of_nonneg_left (add_le_add he hd) hL).trans ?_
    rw [←one_add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hL' hδ
  have hm' : jB u ≤ B := ((jB_norm u).trans (hM u hu)).trans (le_max_right ..)
  refine (hm'.trans (le_mul_of_one_le_right hb.le (le_of_not_ge hm))).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) hδ

end
end MultiplicationBudget.PairBSmooth
