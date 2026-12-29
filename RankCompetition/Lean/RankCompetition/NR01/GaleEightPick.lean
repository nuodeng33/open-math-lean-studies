module

public import RankCompetition.NR01.GaleEightPlane

/-!
# Opposite slopes in a zero weighted moment
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n m : ℕ} [NeZero n] {p : Pair n m}

variable {s : Label m → Bool} {t w : Label m → ℝ}

def Pick (s : Label m → Bool) (t w : Label m → ℝ) :=
  ∃ U, Spoke s t U ∧ ∀ k ∈ U, w k ≠ 0

theorem pick_pair {a b : Label m} (he : t a = t b) (hs : s a ≠ s b)
    (ha : w a ≠ 0) (hb : w b ≠ 0) : Pick s t w := by
  rcases lt_or_gt_of_ne (show a ≠ b from fun h => hs (h ▸ rfl)) with h|h
  · exact ⟨{a,b},Or.inl ⟨a,b,h,he,hs,rfl⟩,by simp [ha,hb]⟩
  exact ⟨{b,a},Or.inl ⟨b,a,h,he.symm,hs.symm,rfl⟩,by simp [ha,hb]⟩

theorem pick_later (ht : Monotone t)
    (hop : ∀ i j, 0 < w i → w j < 0 → s i ≠ s j)
    (he : ∀ u : ℝ, ∑ k, w k * (t k - u) = 0)
    {a b : Label m} (ha : 0 < w a) (hb : w b < 0) (hab : t a < t b)
    (hmin : ∀ i, w i < 0 → t b ≤ t i) : Pick s t w := by
  have hex : ∃ c, 0 < w c ∧ t b ≤ t c := by
    by_contra! hn
    have hle (i : Label m) (_ : i ∈ univ) : w i * (t i-t b) ≤ 0 := by
      rcases lt_trichotomy (w i) 0 with h|h|h
      · exact mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr (hmin i h))
      · rw [h,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (hn i h).le)
    exact (he (t b)).not_lt (sum_neg' hle ⟨a,mem_univ _,
      mul_neg_of_pos_of_neg ha (sub_neg.mpr hab)⟩)
  obtain ⟨c,hc,hbc⟩ := hex
  rcases hbc.eq_or_lt with h|h
  · exact pick_pair h (hop c b hc hb).symm hb.ne hc.ne'
  have h₁ : a < b := lt_of_not_ge fun e => hab.not_ge (ht e)
  have h₂ : b < c := lt_of_not_ge fun e => h.not_ge (ht e)
  exact ⟨{a,b,c},Or.inr ⟨a,b,c,h₁,h₂,hab,h,hop a b ha hb,(hop c b hc hb).symm,rfl⟩,
    by simp [ha.ne',hb.ne,hc.ne']⟩

theorem pick (ht : Monotone t) (hop : ∀ i j, 0 < w i → w j < 0 → s i ≠ s j)
    (hne : w ≠ 0) (h₀ : ∑ k, w k = 0) (h₁ : ∑ k, w k * t k = 0) : Pick s t w := by
  have he (u : ℝ) : ∑ k, w k * (t k-u) = 0 := by
    simp only [mul_sub,sum_sub_distrib,h₁,← sum_mul,h₀,zero_mul,sub_zero]
  have hp : (univ.filter fun k => 0 < w k).Nonempty := by
    by_contra h
    have hh (k : Label m) (_ : k ∈ univ) : w k ≤ 0 :=
      le_of_not_gt fun e => h ⟨k,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact hne (funext fun i => (sum_eq_zero_iff_of_nonpos hh).mp h₀ i (mem_univ _))
  have hn : (univ.filter fun k => w k < 0).Nonempty := by
    by_contra h
    have hh (k : Label m) (_ : k ∈ univ) : 0 ≤ w k :=
      le_of_not_gt fun e => h ⟨k,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact hne (funext fun i => (sum_eq_zero_iff_of_nonneg hh).mp h₀ i (mem_univ _))
  obtain ⟨a,ha,hma⟩ := exists_min_image _ t hp
  obtain ⟨b,hb,hmb⟩ := exists_min_image _ t hn
  have hpa := (mem_filter.mp ha).2
  have hnb := (mem_filter.mp hb).2
  rcases lt_trichotomy (t a) (t b) with h|h|h
  · exact pick_later ht hop he hpa hnb h
      (fun i hi => hmb i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  · exact pick_pair h (hop _ _ hpa hnb) hpa.ne' hnb.ne
  have hop' (i j : Label m) (hi : 0 < (-w) i) (hj : (-w) j < 0) : s i ≠ s j :=
    (hop j i (neg_neg_iff_pos.mp hj) (neg_pos.mp hi)).symm
  have he' (u : ℝ) : ∑ k, (-w) k * (t k-u) = 0 := by
    simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,he,neg_zero]
  obtain ⟨U,hU,hk⟩ := pick_later ht hop' he' (a := b) (b := a)
    (neg_pos.mpr hnb) (neg_neg_iff_pos.mpr hpa) h
    (fun i hi => hma i (mem_filter.mpr ⟨mem_univ _,neg_neg_iff_pos.mp hi⟩))
  exact ⟨U,hU,fun i hi => neg_ne_zero.mp (hk _ hi)⟩

end RankCompetition.NR01.Gale.Small
