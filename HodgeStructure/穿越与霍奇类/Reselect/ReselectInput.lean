import ReselectTruncated

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

open PowerSeries PoleSequence

/-- No forward extension of candidates and no fixed algebraic equation
are assumed. The common late-attainment width is a separate hypothesis.
Different orders of one cost table can be witnessed by different roots. -/
structure Certified {K : Type*} [Field K] (g : OrderFn K)
    (A : ℕ → Set (ℕ → ℕ)) (Q L D M : ℕ) : Prop where
  positive : 0 < L
  degree : 1 ≤ M
  paid : 0 < cheapest A Q
  live : ∀ n ≥ Q, (A n).Nonempty
  cut : ∀ n ≥ Q, ∀ m ≥ n, ∀ f ∈ A m, ∃ h ∈ A n, ∀ j ≤ n, h j = f j
  cap : ∀ n ≥ Q, ∀ f ∈ A n, ∀ j ≤ n, f j ≤ D*j
  late : ∀ n ≥ Q, ∀ f ∈ A n, ∃ j, 0 < j ∧ j ≤ n ∧ n < j+L ∧ rate f n * j = f j
  realizes : ∀ n ≥ Q, ∀ f ∈ A n, ∀ j ≤ n, 0 < f j →
    ∃ p : K⟦X⟧, g.Truncated M n p ∧ g.poles p j = f j ∧ ∀ i ≤ n, g.poles p i ≤ f i

variable {K : Type*} [Field K] {g : OrderFn K} {M : ℕ}
variable {A : ℕ → Set (ℕ → ℕ)} {Q L D : ℕ} {n m : ℕ} {f : ℕ → ℕ}


namespace Certified

theorem paid_rate (c : Certified g A Q L D M) (hn : Q ≤ n) (hf : f ∈ A n) :
    0 < rate f n := by
  obtain ⟨h,hh,e⟩ := c.cut Q le_rfl n hn f hf
  have hm := c.cap Q le_rfl _ hh 0 (Nat.zero_le _)
  have ht := bill_le h Q (by simpa using hm)
  rw [cut_rate e] at ht
  have hp := c.paid.trans_le (cheap_le hh)
  have hu : 0 < rate f Q := by
    by_contra! h'
    exact (Nat.cast_pos.mpr hp).not_ge
      (ht.trans (mul_nonpos_of_nonpos_of_nonneg h' (Nat.cast_nonneg _)))
  exact hu.trans_le (rate_le _ _ fun i hi => le_rate _ (hi.trans hn))

theorem jump (c : Certified g A Q L D M) (hn : Q ≤ n) (hm : M*n ≤ m)
    (hf : f ∈ A m) : rate f n < rate f m := by
  have hnm : n ≤ m := (Nat.le_mul_of_pos_left n c.degree).trans hm
  have hq := hn.trans hnm
  obtain ⟨h,hh,e⟩ := c.cut _ hn _ hnm _ hf
  obtain ⟨j,hj,hi,_,hr⟩ := c.late _ hn _ hh
  have hpos : (0:ℝ) < h j := hr ▸ mul_pos (c.paid_rate hn hh) (Nat.cast_pos.mpr hj)
  rw [e j hi] at hpos
  rw [cut_rate e,e j hi] at hr
  obtain ⟨p,hp,he,hle⟩ := c.realizes _ hq _ hf j (hi.trans hnm) (Nat.cast_pos.mp hpos)
  by_contra! hu
  have hcmp (i) (hit : i ≤ m) : g.poles p i*j ≤ g.poles p j*i := by
    rw [he]
    apply (Nat.mul_le_mul_right j (hle i hit)).trans
    rcases i.eq_zero_or_pos with h₀|h₀
    · subst i
      have hz := c.cap m hq f hf 0 (Nat.zero_le _)
      simp [show f 0 = 0 by simpa using hz]
    have hsub := (div_le_iff₀ (Nat.cast_pos.mpr h₀)).mp ((le_rate f hit).trans hu)
    have hp' := mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg j)
    rw [mul_right_comm (rate f n),hr] at hp'
    exact_mod_cast hp'
  apply (g.earlier hp hj (he.symm ▸ Nat.cast_pos.mp hpos) hcmp).not_ge
  exact (Nat.mul_le_mul_left M hi).trans hm

theorem into (c : Certified g A Q L D M) : Family A Q L D :=
  ⟨c.positive,c.live,c.cut,c.cap,c.late,fun _ hn =>
    ⟨_,Nat.le_mul_of_pos_left _ c.degree,fun _ hf => c.jump hn le_rfl hf⟩⟩

end Certified


end Reselection
end
