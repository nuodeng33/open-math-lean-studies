module

public import ActivationBudget.Main

@[expose] public section
namespace MultiplicationBudget.ActivationPartition
open Finset ActivationBudget
noncomputable section

/-- Actual dyadic index for points above the positive cutoff M. -/
def dyadicIndex (M : ℝ) (z : ℕ) : ℕ := ⌊logTwo z - logTwo M⌋₊

def occupied (P : Finset ℕ) (M : ℝ) : Finset ℕ :=
  (above P M).image (dyadicIndex M)

lemma logTwo_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logTwo x ≤ logTwo y ↔ x ≤ y := by
  have h : 0 < Real.log 2 := by linarith [log_two_bounds.1]
  unfold logTwo
  rw [div_le_div_iff_of_pos_right h,Real.log_le_log_iff hx hy]

lemma logTwo_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logTwo x < logTwo y ↔ x < y := by
  have h : 0 < Real.log 2 := by linarith [log_two_bounds.1]
  unfold logTwo
  rw [div_lt_div_iff_of_pos_right h,Real.log_lt_log_iff hx hy]

lemma dyadic_bounds (M : ℝ) (z : ℕ) (hM : 0 < M) (hz : M < (z:ℝ)) :
    (2:ℝ)^(dyadicIndex M z)*M ≤ z ∧ (z:ℝ) < (2:ℝ)^(dyadicIndex M z+1)*M := by
  have hzp : 0 < (z:ℝ) := hM.trans hz
  have hnon : 0 ≤ logTwo z-logTwo M := sub_nonneg.mpr ((logTwo_le_iff hM hzp).mpr hz.le)
  have hf := Nat.floor_le hnon
  have hg := Nat.lt_floor_add_one (logTwo z-logTwo M)
  change (dyadicIndex M z:ℝ) ≤ logTwo z-logTwo M at hf
  change logTwo z-logTwo M < (dyadicIndex M z:ℝ)+1 at hg
  constructor
  · apply (logTwo_le_iff (by positivity) hzp).mp
    rw [logTwo_pow_mul M hM]
    linarith
  · apply (logTwo_lt_iff hzp (by positivity)).mp
    rw [logTwo_pow_mul M hM]
    push_cast
    linarith

lemma dyadic_unique (M : ℝ) (z k : ℕ) (hM : 0 < M) (hz : M < (z:ℝ))
    (hlo : (2:ℝ)^k*M ≤ z) (hhi : (z:ℝ) < (2:ℝ)^(k+1)*M) :
    dyadicIndex M z = k := by
  obtain ⟨hl,hh⟩ := dyadic_bounds M z hM hz
  by_contra hn
  rcases lt_or_gt_of_ne hn with hab | hab
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show dyadicIndex M z+1 ≤ k by omega)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hp hM.le).trans hlo)) hh
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show k+1 ≤ dyadicIndex M z by omega)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hp hM.le).trans hl)) hhi

theorem bucket_iff (P : Finset ℕ) (M : ℝ) (hM : 0 < M) (z k : ℕ) :
    z ∈ bucket P M (dyadicIndex M) k ↔
      z ∈ P ∧ M < (z:ℝ) ∧ (2:ℝ)^k*M ≤ z ∧ (z:ℝ) < (2:ℝ)^(k+1)*M := by
  constructor
  · intro h
    obtain ⟨ha,hi⟩ := mem_filter.mp h
    obtain ⟨hp,hz⟩ := mem_filter.mp ha
    obtain ⟨hl,hh⟩ := dyadic_bounds M z hM hz
    rw [hi] at hl hh
    exact ⟨hp,hz,hl,hh⟩
  · rintro ⟨hp,hz,hl,hh⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hz⟩,dyadic_unique M z k hM hz hl hh⟩

lemma occupied_bounds (P : Finset ℕ) (M : ℝ) (hM : 0 < M) :
    ∀ z ∈ above P M, dyadicIndex M z ∈ occupied P M ∧
      (2:ℝ)^(dyadicIndex M z)*M ≤ z ∧ (z:ℝ) < (2:ℝ)^(dyadicIndex M z+1)*M := by
  intro z hz
  exact ⟨mem_image_of_mem _ hz,dyadic_bounds M z hM (mem_filter.mp hz).2⟩

lemma bucket_partition (P : Finset ℕ) (M : ℝ) :
    (occupied P M).biUnion (bucket P M (dyadicIndex M)) = above P M := by
  ext z
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hk).1
  · intro h
    exact mem_biUnion.mpr ⟨dyadicIndex M z,mem_image_of_mem _ h,mem_filter.mpr ⟨h,rfl⟩⟩

lemma bucket_disjoint (P : Finset ℕ) (M : ℝ) :
    (↑(occupied P M) : Set ℕ).PairwiseDisjoint (bucket P M (dyadicIndex M)) := by
  intro k _ l _ h
  change Disjoint (bucket P M (dyadicIndex M) k) (bucket P M (dyadicIndex M) l)
  rw [Finset.disjoint_left]
  intro z hk hl
  exact h ((mem_filter.mp hk).2.symm.trans (mem_filter.mp hl).2)

lemma occupied_nonempty_bucket (P : Finset ℕ) (M : ℝ) {k : ℕ}
    (hk : k ∈ occupied P M) : (bucket P M (dyadicIndex M) k).Nonempty := by
  obtain ⟨z,hz,h⟩ := mem_image.mp hk
  exact ⟨z, mem_filter.mpr ⟨hz,h⟩⟩

end
end MultiplicationBudget.ActivationPartition
