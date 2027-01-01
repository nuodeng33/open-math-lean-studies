import ShortSpanIntegers

namespace ShortSpan

open Module

variable {I J : Type*} [Fintype I] {A : J → I → ℤ} {N : ℕ}

def generated (A : J → I → ℤ) (N : ℕ) :=
  ∀ x, lift x ∈ full A → x ∈ Submodule.span ℤ (shortSet A N)

theorem saturated (he : short A N = full A) :
    generated A (Fintype.card I * N) := by
  classical
  obtain ⟨T, ht, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ (lift : (I → ℤ) → I → ℚ)) (Set.empty_subset (shortSet A N))
  let y (j : T) : I → ℤ := j.val
  have hy : LinearIndependent ℚ (fun j => lift (y j)) := hi
  let : Finite T := hy.finite
  let := Fintype.ofFinite T
  have hcard : Fintype.card T ≤ Fintype.card I := by
    simpa [finrank_pi] using hy.fintype_card_le_finrank
  have hm : full A ≤ Submodule.span ℚ (Set.range (fun j => lift (y j))) := by
    rw [← he]
    unfold short
    apply Submodule.span_le.mpr
    rw [Set.image_eq_range lift T] at hs
    exact hs
  intro x hx
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hm hx)
  have hy' : ∀ j, limited N (y j) := fun j => (ht j.property).2
  let B := Submodule.span ℤ (shortSet A (Fintype.card I * N))
  have hr : x - integralPart y c ∈ B := by
    apply Submodule.subset_span
    constructor
    · rw [lift_remainder hc]
      exact (full A).sum_mem fun j _ => (full A).smul_mem _ (ht j.property).1
    intro i
    exact (remainder_bound hc hy' i).trans
      (Int.ofNat_le.mpr (Nat.mul_le_mul_right N hcard))
  have hf : integralPart y c ∈ B := by
    apply B.sum_mem
    intro j _
    apply B.smul_mem
    apply Submodule.subset_span
    refine ⟨(ht j.property).1, ?_⟩
    have : Nonempty T := ⟨j⟩
    have hh : 1 ≤ Fintype.card I := Fintype.card_pos.trans_le hcard
    intro i
    exact (hy' j i).trans (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left N hh))
  simpa only [sub_add_cancel] using B.add_mem hr hf

end ShortSpan
