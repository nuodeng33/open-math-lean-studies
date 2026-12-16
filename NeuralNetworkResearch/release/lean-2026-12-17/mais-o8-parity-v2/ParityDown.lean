import ParityBridge

/-! A stronger form of the §5 `persistent` check: a single training
    tie already suffices. Physical weights, including the top, are kept. -/
noncomputable section
namespace MAIS.CoinLine.Parity.DownCheck
open Mixed Finset
attribute [local irreducible] positive negative positives negatives live

def down (s : Fr) (r : ℝ) : Hidden := (414 * (r*s.2), -(r*s.2), -(r*s.1))

theorem formula (s : Fr) (r : ℝ) (i : Site) :
    g (down s r) i =
      r * ((414 : ℝ) * s.2 - (((s.1*c i + s.2*p i : ℕ)) : ℝ)) := by
  simp only [down,g,gate,x]
  push_cast
  ring

theorem rectified (s : Fr) {r : ℝ} (hr : 0 < r) (i : Site) :
    max (g (down s r) i) 0 = r * (H s (p i) (c i) : ℝ) := by
  rw [formula,H,Nat.sub_sub]
  rcases le_total (s.1*c i + s.2*p i) (414*s.2) with h|h
  · rw [Nat.cast_sub h,Nat.cast_mul (α:=ℝ) 414 s.2,Nat.cast_ofNat]
    have ht : ((s.1*c i + s.2*p i : ℕ) : ℝ) ≤ 414*s.2 := by exact_mod_cast h
    exact max_eq_left (mul_nonneg hr.le (sub_nonneg.mpr ht))
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,mul_zero]
    have ht : (414 : ℝ)*s.2 ≤ ((s.1*c i + s.2*p i : ℕ) : ℝ) := by exact_mod_cast h
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ht))

theorem term_eq {s : Fr} (hg : s.2 < s.1) {r : ℝ} (hr : 0 < r) (i : Site) :
    weight eps i * label i * max (g (down s r) i) 0 =
    (eps/(L:ℝ)^2 * r) * ((site s true i:ℝ) - site s false i) := by
  rw [rectified _ hr]
  by_cases hi : i.1.val = 0
  · have he : H s (p i) (c i) = 0 := by
      have h : 414*s.2 ≤ s.1*c i := by
        rw [Nat.mul_comm 414, (encoded i).2.2.2.2.mp hi]
        exact Nat.mul_le_mul hg.le (by decide)
      unfold H
      omega
    simp [site,he]
  rw [weight,if_neg hi,zero_add]
  by_cases hp : p i < c i <;> simp [site,label,hp] <;> ring

theorem balanced_eq {s : Fr} (hg : s.2 < s.1) (hs : 0 < s.2)
    {r : ℝ} (hr : 0 < r) (h : balanced (down s r)) : lo s = hi s := by
  unfold balanced at h
  simp only [term_eq hg hr, ← Finset.mul_sum, Finset.sum_sub_distrib] at h
  have hk : 0 < eps/(L:ℝ)^2 * r := by
    have hh := input.2.2.1
    have hn : 0 < L := by decide
    positivity
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk.ne')
  have hsum : (∑ i : Site, site s true i) = ∑ i : Site, site s false i := by
    exact_mod_cast hh
  rw [lo,hi,grid_total _ hs hg,grid_total _ hs hg,hsum]

theorem strict_negative {s : Fr} {r : ℝ} (hr : 0 < r)
    (hi : (negatives (down s r)).Nonempty) : s.1 < 412*s.2 := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨hg,hp⟩ := (memN (i:=i) (u:=down s r)).mp hi
  rw [formula] at hg
  have hx := sub_pos.mp ((mul_pos_iff_of_pos_left hr).mp hg)
  have hn : s.1*c i + s.2*p i < 414*s.2 := by exact_mod_cast hx
  have hc : 1 ≤ c i := (encoded i).2.1
  have hp' : 2 ≤ p i := by omega
  have he := Nat.mul_le_mul_left s.1 hc
  have he' := Nat.mul_le_mul_left s.2 hp'
  omega

theorem blocked {U : Hidden} (hp : U.2.1 < 0) (hc : U.2.2 < U.2.1)
    (hx : gate U (probe L) = 0) (ht : ∃ i : Site, g U i = 0)
    (h : balanced U) (hn : (negatives U).Nonempty) : False := by
  obtain ⟨i,hi⟩ := ht
  simp only [g,gate,x] at hi
  simp only [input.2.2.2.2,gate,mul_zero,add_zero] at hx
  have hb : 0 < c i := (encoded i).2.1
  have hb' : 0 < (c i:ℝ) := by exact_mod_cast hb
  have hh : (p i:ℝ) + (c i:ℝ) < 414 := by
    by_contra! hh
    have h1 := mul_le_mul_of_nonpos_left hh hp.le
    linarith [mul_lt_mul_of_pos_right hc hb']
  have h' : p i + c i < 414 := by exact_mod_cast hh
  let s : Fr := (414-p i,c i)
  have hg : s.2 < s.1 := by dsimp only [s]; omega
  let r := -U.2.1 / (c i:ℝ)
  have hr : 0 < r := div_pos (neg_pos.mpr hp) hb'
  have he : r * (c i:ℝ) = -U.2.1 := div_mul_cancel₀ _ hb'.ne'
  have hu : U = down s r := by
    unfold down s
    dsimp only
    rw [he,Nat.cast_sub (by omega : p i ≤ 414),Nat.cast_ofNat]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · linarith
    · linarith
    · apply mul_right_cancel₀ hb'.ne'
      rw [neg_mul,mul_right_comm r,he]
      linarith
  rw [hu] at h hn
  exact no_balance hb (show s.1 ≤ 414 from Nat.sub_le ..) hg (strict_negative hr hn)
    (balanced_eq hg hb hr h)

end MAIS.CoinLine.Parity.DownCheck
