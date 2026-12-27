module

public import LogRank.ErrorEnergy

/-! Both retained sets have density at least 7/8. On the column
side the truncation threshold decreases as the errors thin out. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open Finset Matrix LogRank.Positive

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {R d : ℕ}

theorem keep (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) {t : ℝ} (ht : 0 < t)
    (he : (∑ x, v x) ≤ t) :
    ∃ S : Finset X, 7*Fintype.card X ≤ 8*S.card ∧
      ∀ x ∈ S, (Fintype.card X:ℝ) * v x ≤ 8*t := by
  classical
  let S := univ.filter fun x => (Fintype.card X:ℝ)*v x ≤ 8*t
  refine ⟨S,?_,fun x hx => (mem_filter.mp hx).2⟩
  have hh : ((univ \ S).card:ℝ)*(8*t) ≤ Fintype.card X * ∑ x, v x := by
    rw [← nsmul_eq_mul,← sum_const,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ S))
      (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (hv x)))
    apply sum_le_sum
    intro x hx
    apply le_of_not_ge
    exact fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hl : (8:ℝ)*(univ \ S).card ≤ Fintype.card X := by
    apply le_of_mul_le_mul_right _ ht
    exact (show (8:ℝ)*(univ \ S).card*t=(univ \ S).card*(8*t) by ring).le.trans
      (hh.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))
  have hn : 8*(univ \ S).card ≤ Fintype.card X := by exact_mod_cast hl
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hn
  omega

theorem trim [Nonempty X] [Nonempty Y] (h : SparseAt f b d)
    (hr : (bitMatrix f).rank ≤ R) (hd : 0 < d) :
    ∃ (S : Finset X) (T : Finset Y) (P : Matrix X X ℝ),
      P*error f b = error f b ∧ 3*(Fintype.card X*Fintype.card Y) ≤ 4*(S.card*T.card) ∧
      (∀ i ∈ S, (Fintype.card X:ℝ)*(∑ j, P i j ^ 2) ≤ 8*((R:ℝ)+1)) ∧
      (∀ y ∈ T, (d:ℝ)*(∑ x, error f b x y ^ 2) ≤ 8*Fintype.card X) := by
  obtain ⟨P,he,ht⟩ := OrthogonalBound.make (error f b)
  have hl : (error f b).rank ≤ R+1 := (color_rank_le f _).trans (Nat.add_le_add_right hr 1)
  obtain ⟨S,hs,hS⟩ := keep (fun i => ∑ j, P i j ^ 2) (fun _ => sum_nonneg fun _ _ =>
    sq_nonneg _) (by positivity : 0 < (R:ℝ)+1) (by rw [ht]; exact_mod_cast hl)
  have hx : 0 < (Fintype.card X:ℝ) := by positivity
  have hy : 0 < (Fintype.card Y:ℝ) := by positivity
  have hm : ∑ y, ((d:ℝ)*∑ x, error f b x y ^ 2) ≤ Fintype.card X*(Fintype.card Y:ℝ) := by
    rw [← mul_sum,column_energy]
    exact_mod_cast (show d*misses f univ univ b ≤ _ by unfold SparseAt at h; rw [mul_assoc] at h; omega)
  obtain ⟨T,hT,ht⟩ := keep _ (fun y => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sq_nonneg _)) (mul_pos hx hy) hm
  refine ⟨S,T,P,he,?_,hS,fun y hy' => ?_⟩
  · nlinarith only [Nat.mul_le_mul hs hT,Nat.zero_le (Fintype.card X*Fintype.card Y)]
  apply le_of_mul_le_mul_left _ hy
  exact (ht y hy').trans_eq (by ring)

end LogRank.SparsePhase
