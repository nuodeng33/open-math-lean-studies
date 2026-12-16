import ParityTop
import ParityModel

/-! The arithmetic contradiction as an assertion about the *actual* full
training weights and rectified affine gates. No witness list or oracle. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset

def balanced (u : Hidden) : Prop :=
  ∑ i : Datum L, weight eps i * label i * max (g u i) 0 = 0

def probeRay (a b : ℕ) (r : ℝ) : Hidden := (-414 * (r*b), r*b, -(r*a))

private def topTerm (a b : ℕ) (i : Datum L) :=
  if i.1.val = 0 then rect a b i.2.val L else 0

private def lowerTerm (a b : ℕ) (i : Datum L) : ℤ :=
  if i.1.val = 0 then 0 else
    if p i < c i then ↑(rect a b (p i) (c i)) else -↑(rect a b (p i) (c i))

private theorem top_total (a b : ℕ) : ∑ i : Datum L, topTerm a b i = topSum a b := by
  rw [Fintype.sum_prod_type]
  let t : Fin L := ⟨0, by decide⟩
  rw [sum_eq_single t]
  · change (∑ i : Fin L, rect a b i.val L) = _
    exact Fin.sum_univ_eq_sum_range (fun p => rect a b p L) L
  · intro i _ hi
    have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
    simp only [topTerm, if_neg h, sum_const_zero]
  · intro h
    exact (h (mem_univ t)).elim

theorem rect_gate (a b : ℕ) {r : ℝ} (hr : 0 < r) (i : Datum L) :
    max (g (probeRay a b r) i) 0 = r * (rect a b (p i) (c i) : ℝ) := by
  have he : g (probeRay a b r) i =
      r * (((p i*b : ℕ) : ℝ) - ((414*b + c i*a : ℕ) : ℝ)) := by
    unfold g gate probeRay x
    push_cast; ring
  rw [he]
  unfold rect
  rcases le_total (414*b+c i*a) (p i*b) with hl|hl
  · rw [Nat.cast_sub hl, max_eq_left (mul_nonneg hr.le (sub_nonneg.mpr (by exact_mod_cast hl)))]
  · rw [Nat.sub_eq_zero_of_le hl, Nat.cast_zero, mul_zero,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (by exact_mod_cast hl)))]

private theorem per_site (a b : ℕ) {r : ℝ} (hr : 0 < r) (i : Datum L) :
    weight eps i * label i * max (g (probeRay a b r) i) 0 =
      (r * (eps / L^2 / 308947)) *
        (308947 * (lowerTerm a b i : ℝ) + 762364076 * (topTerm a b i : ℝ)) := by
  rw [rect_gate a b hr]
  by_cases h : i.1.val = 0
  · have hC : c i = L := (encoded i).2.2.2.2.mp h
    have hp : p i = i.2.val := by rw [p, hC, if_pos i.2.isLt]
    simp only [weight,label,lowerTerm,topTerm,if_pos h,hp,hC,if_pos i.2.isLt,Int.cast_zero]
    norm_num [L,eps]
    ring
  · simp only [weight,label,lowerTerm,topTerm,if_neg h]
    split <;> push_cast <;> ring

theorem necessary_top_div {a b : ℕ} {r : ℝ} (hr : 0 < r) (h : balanced (probeRay a b r)) :
    308947 ∣ topSum a b := by
  unfold balanced at h
  simp_rw [per_site a b hr] at h
  rw [← mul_sum,sum_add_distrib, ← mul_sum, ← mul_sum, ← Int.cast_sum, ← Nat.cast_sum,
    top_total] at h
  have hr' : r * (eps / L^2 / 308947) ≠ 0 := by
    have he := input.2.2.1
    have hl : 0 < L := by decide
    positivity
  have h' := (mul_eq_zero.mp h).resolve_left hr'
  have hz : 308947 * (∑ i : Datum L, lowerTerm a b i) + 762364076 * (topSum a b : ℤ) = 0 := by
    exact_mod_cast h'
  have hd : (308947 : ℤ) ∣ 762364076 * (topSum a b : ℤ) := by
    refine ⟨-(∑ i : Datum L, lowerTerm a b i), ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  have hd' : 308947 ∣ 762364076 * topSum a b := by exact_mod_cast hd
  have hc : Nat.Coprime 308947 762364076 := by decide
  exact hc.dvd_of_dvd_mul_left hd'


private theorem strict_sum {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i, f i ≤ 0) (j : ι) (hj : f j < 0) : (∑ i, f i) < 0 := by
  have hs : ∑ i, f i < ∑ _i : ι, (0:ℝ) := by
    apply sum_lt_sum
    · exact fun i _ => h i
    · exact ⟨j,mem_univ j,hj⟩
  rwa [sum_const_zero] at hs

private theorem live_positive {u : Hidden} (h : balanced u)
    (hpos : ∃ i : Datum L, 0 < g u i) :
    ∃ i : Datum L, p i < c i ∧ 0 < g u i := by
  by_contra! hn
  have hW := weight_pos (L := L) input.2.2.1 input.2.2.2.1.le
  have hle (i : Datum L) : weight eps i * label i * max (g u i) 0 ≤ 0 := by
    unfold label
    split
    · next hp => rw [max_eq_right (hn i hp),mul_zero]
    · rw [mul_neg_one]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hW i).le) (le_max_right _ _)
  obtain ⟨j,hj⟩ := hpos
  have hn' : ¬ p j < c j := fun hp => (not_le.mpr hj) (hn j hp)
  have hlt : weight eps j * label j * max (g u j) 0 < 0 := by
    rw [label,if_neg hn',mul_neg_one,max_eq_left hj.le]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hW j)) hj
  have hs := strict_sum (fun i : Datum L => weight eps i * label i * max (g u i) 0) hle j hlt
  exact hs.ne h

theorem blocked_ray {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 827)
    {r : ℝ} (hr : 0 < r) (h : balanced (probeRay a b r)) :
    ∀ i : Datum L, g (probeRay a b r) i ≤ 0 := by
  by_contra! hn
  obtain ⟨i,hp,hi⟩ := live_positive h hn
  have hrect : 0 < rect a b (p i) (c i) := by
    have h0 := rect_gate a b hr i
    rw [max_eq_left hi.le] at h0
    rw [h0] at hi
    have hpos := pos_of_mul_pos_right hi hr.le
    exact_mod_cast hpos
  have hc : c i ≤ 827 := (encoded i).2.2.1
  unfold rect at hrect
  have hp' := Nat.mul_le_mul_right b (show p i + 1 ≤ c i from hp)
  rw [Nat.add_mul,one_mul] at hp'
  have hab : a < b := by
    by_contra! hg
    have hmul := Nat.mul_le_mul_left (c i) hg
    omega
  have hmul := Nat.mul_le_mul_right (b-a) hc
  rw [Nat.mul_sub,Nat.mul_sub] at hmul
  have hmul' := Nat.mul_le_mul_left 827 hab.le
  have hp0 : b < 413*b - 827*a := by omega
  exact top_no_div ha hb hb' hp0 (necessary_top_div hr h)

/-- The full decreasing-coin, increasing-price tied case in Appendix A:
    balance forces every training gate to be closed at the endpoint. -/
theorem no_mixed_probe_tie {u : Hidden}
    (hp : 0 < u.2.1) (hc : u.2.2 < 0) (hx : gate u (probe L) = 0)
    (ht : ∃ i : Datum L, g u i = 0) (h : balanced u) :
    ∀ i : Datum L, g u i ≤ 0 := by
  obtain ⟨i,hi⟩ := ht
  rw [input.2.2.2.2] at hx
  unfold g gate x at hi
  unfold gate at hx
  dsimp only at hx hi
  have hb0 : 0 < c i := (encoded i).2.1
  have hb : 0 < (c i : ℝ) := by exact_mod_cast hb0
  have ha' : (414 : ℝ) < p i := by
    by_contra! he
    nlinarith [mul_neg_of_neg_of_pos hc hb, mul_le_mul_of_nonneg_left he hp.le]
  have ha : 414 < p i := by exact_mod_cast ha'
  let r := u.2.1 / (c i : ℝ)
  have hr : 0 < r := div_pos hp hb
  have hu : u = probeRay (p i - 414) (c i) r := by
    have he : r * (c i : ℝ) = u.2.1 := div_mul_cancel₀ _ hb.ne'
    unfold probeRay
    rw [he, Nat.cast_sub ha.le, Nat.cast_ofNat]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · linarith
    · apply mul_right_cancel₀ hb.ne'
      rw [neg_mul, mul_right_comm r, he]
      linarith
  rw [hu] at h ⊢
  exact blocked_ray (Nat.sub_pos_of_lt ha) hb0 (encoded i).2.2.1 hr h

end MAIS.CoinLine.Parity
