import PowerSlotsCollect

namespace PowerSlots

open Finset
variable {ι : Type} [Fintype ι] {p n : ℕ}

theorem counts_exist {u a b : ι → ℚ} (h : Schedule p n u a b) (k : ℕ) :
    ∃ L D : ℕ, 0 < D ∧ ∀ t : ℕ, L < t → D ∣ t →
    ∃ c : ι → ℕ, (∀ i, k < c i) ∧ (∀ i, (c i:ℚ) = t * a i + b i) := by
  obtain ⟨D,hD,hd⟩ := denominator a
  obtain ⟨L,_,hl⟩ := expand_gap a (fun i => (k:ℚ)-b i) h.1
  refine ⟨L,D,hD, fun t ht hdt => ?_⟩
  have he (i : ι) : ∃ m : ℕ, k < m ∧ (m:ℚ) = t * a i + b i := by
    have hlt : (k:ℚ) < t * a i + b i := by
      rw [← sub_lt_iff_lt_add]
      apply lt_trans (hl i)
      exact mul_lt_mul_of_pos_right (by exact_mod_cast ht) (h.1 i)
    have hw : Whole (t * a i + b i) := by
      apply whole_add _ (h.2.1 i)
      obtain ⟨q,hq⟩ := hdt
      rw [hq, mul_comm D, Nat.cast_mul, mul_assoc]
      exact whole_mul (whole_nat _) (hd i)
    obtain ⟨m,hm⟩ := nat_of_whole hw (le_trans (Nat.cast_nonneg _) hlt.le)
    rw [← hm] at hlt
    exact ⟨m, by exact_mod_cast hlt, hm⟩
  choose c hc heq using he
  exact ⟨c,hc,heq⟩

theorem restore {u : ι → ℕ} {a b : ι → ℚ}
    (h : Schedule p n (fun i => ↑(u i)) a b)
    (t : ℕ) (c : ι → ℕ) (hc : ∀ i, (c i:ℚ) = t * a i + b i) :
    (∑ i, c i * (t + u i)^p) = ((∑ i, c i) + n) * t^p := by
  have hq := exact_cost h t
  unfold cost at hq
  simp_rw [← hc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hq
  have h' := sub_eq_iff_eq_add'.mp hq
  rw [← add_mul] at h'
  exact_mod_cast h'

end PowerSlots
