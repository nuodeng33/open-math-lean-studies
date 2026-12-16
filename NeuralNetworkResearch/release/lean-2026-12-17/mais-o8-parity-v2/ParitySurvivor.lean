import ParityNear

/-! The Appendix A conclusion for ε,L in the Parity main theorem,
    including a direct estimate in the unbounded separator branch. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real Set
open scoped Topology
attribute [local irreducible] positive negative positives negatives live

theorem unbounded_separator_fixed {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} (hy : motion η Y) (ha : ∀ n, 0 < a (Y n))
    (ht : Tendsto (ts Y) atTop atTop) : Fixed Y := by
  have hab : ∀ᶠ n in atTop, w (Y n) ≤ 0 → w (Y (n+1)) ≤ 0 := by
    filter_upwards [large_coordinates he hy ha ht, read_lower he he' hy ha ht,
      ht.eventually (eventually_ge_atTop (10^18)), small_sep_step he he' hy ha ht]
      with n hn hr hn' hd hw
    by_cases hw' : -(ts Y n)/4 ≤ w (Y n)
    · have hs := near_slope hn' rfl hn.2.1 hw' hr
      unfold w
      rw [hy,slope_update]
      exact add_nonpos hw (mul_nonpos_of_nonneg_of_nonpos (mul_pos he (ha n)).le hs)
    · have hp := (abs_le.mp (price_control he hy ha n)).2
      have hx := (abs_le.mp (coord_control he hy ha n)).2
      simp only [w,input.2.2.2.2,gate,mul_zero,add_zero] at hw' ⊢
      linarith [hn.1]
  rcases sign_persistence hab with h|h
  · right
    filter_upwards [h] with n hn
    rw [probe_iff (ha n)]
    exact not_lt.mpr hn
  · left
    filter_upwards [h] with n hn
    rw [probe_iff (ha n)]
    exact lt_of_not_ge hn

theorem freezes {η : ℝ} {Y : ℕ → State} (hy : motion η Y)
    {n : ℕ} (hn : ¬(live L (u (Y n))).Nonempty) : Fixed Y := by
  have he : update L eps η (Y n) = Y n := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    have hK : live L (Y n 0).2 = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp only [update,hK,sum_empty,mul_zero,add_zero]
  have h : ∀ᶠ k in atTop, Y k = Y n := by
    apply eventually_atTop.mpr
    refine ⟨n,fun k hk => ?_⟩
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hy k,ih,he]
  by_cases hp : 0 < f (Y n) (probe L)
  · exact .inl (h.mono fun k hk => hk.symm ▸ hp)
  · exact .inr (h.mono fun k hk => hk.symm ▸ hp)

theorem positive_fixed {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} (hy : motion η Y) (ha : ∀ n, 0 < a (Y n)) : Fixed Y := by
  by_cases ha' : ∀ n, (live L (u (Y n))).Nonempty
  swap
  · obtain ⟨n,hn⟩ := not_forall.mp ha'
    exact freezes hy hn
  by_cases hb : BddAbove (range (ts Y))
  · exact bounded_separator_fixed he hy ha ha' hb
  apply unbounded_separator_fixed he he' hy ha
  apply tendsto_atTop.2
  intro d
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := not_bddAbove_iff.mp hb d
  exact eventually_atTop.mpr ⟨k,fun n hn => hk.le.trans (increasing_sep he hy ha hn)⟩

def fixedStrict (Y : ℕ → State) :=
  (∀ᶠ n in atTop, 0 < a (Y n)) ∨ (∀ᶠ n in atTop, a (Y n) < 0)

theorem fixed_sign_fixed {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} (hy : motion η Y) (ha : fixedStrict Y) : Fixed Y := by
  rcases ha with ha|ha
  · obtain ⟨k,hk⟩ := eventually_atTop.mp ha
    let V : ℕ → State := fun n => Y (k+n)
    have hv : motion η V := by
      intro n
      simp only [V,← Nat.add_assoc, hy (k+n)]
    have ht (P : State → Prop) (h : ∀ᶠ n in atTop, P (V n)) : ∀ᶠ n in atTop, P (Y n) := by
      obtain ⟨m,hm⟩ := eventually_atTop.mp h
      apply eventually_atTop.mpr
      refine ⟨k+m,fun n hn => ?_⟩
      have h' := hm (n-k) (by omega)
      simp only [V,Nat.add_sub_of_le (show k ≤ n by omega)] at h'
      exact h'
    exact (positive_fixed he he' hv (fun n => hk _ (Nat.le_add_right k n))).imp
      (ht (fun S => 0 < f S (probe L))) (ht (fun S => ¬0 < f S (probe L)))
  · right
    filter_upwards [ha] with n hn
    rw [not_lt,f,Fin.sum_univ_one]
    exact mul_nonpos_of_nonpos_of_nonneg hn.le (le_max_right _ _)

end MAIS.CoinLine.Parity
