import ParityEnergy

/-! Absorption of a nonpositive probe when the separator diverges. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology
attribute [local irreducible] positive negative positives negatives live

theorem near_gate {S : State} {t : ℝ} (ht : 0 < t) (he : sep (u S) = t)
    (hx : |(u S).1| ≤ (10001/10000)*t) (hw : -t/4 ≤ w S)
    {i : Site} (hp : p i < c i) : t/1000 ≤ g (u S) i := by
  have hw' : -t/4 ≤ (u S).1 + 414 * (u S).2.1 := by
    simpa only [w,input.2.2.2.2,gate,mul_zero,add_zero,zero_mul,mul_comm] using hw
  have heq : 414 * g (u S) i =
      ((p i:ℝ) + c i) * ((u S).1 + 414 * (u S).2.1) +
      (414 - (p i:ℝ) - c i) * (u S).1 + 414 * (c i:ℝ) * t := by
    rw [← he]
    simp only [g,gate,x,sep]
    ring
  have hpc : (p i:ℝ) + 1 ≤ c i := by exact_mod_cast hp
  have hc : (1:ℝ) ≤ c i := by exact_mod_cast (encoded i).2.1
  have hp0 : (0:ℝ) ≤ p i := by positivity
  have h1 := mul_le_mul_of_nonneg_left hw' (add_nonneg hp0 (le_trans zero_le_one hc))
  have h2 := mul_le_mul_of_nonneg_right hpc ht.le
  have h3 := mul_le_mul_of_nonneg_right hc ht.le
  have h4 := mul_nonneg hp0 ht.le
  rcases le_total 0 (414 - (p i:ℝ) - c i) with hs|hs
  · linarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hs]
  · linarith [mul_le_mul_of_nonpos_left (abs_le.mp hx).2 hs]

private theorem tiny_fee {S : State} {i : Site} {t : ℝ} (h : 1 ≤ t) (ha : t/2 ≤ a S)
    (hg : t/1000 ≤ g (u S) i) (hp : p i < c i) :
    fee S i ≤ weight eps i * (800000000/t) := by
  have ht : 0 < t := by linarith
  have hi : (p i:ℝ) ≤ 827 := by exact_mod_cast (encoded i).1
  have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
  have hf : t/2000 ≤ f S (x i) := by
    rw [f,Fin.sum_univ_one]
    change _ ≤ a S * max (g (u S) i) 0
    rw [max_eq_left (by linarith : 0 ≤ g (u S) i)]
    linarith [mul_le_mul ha hg (by positivity) (by linarith : 0 ≤ a S),
      mul_le_mul_of_nonneg_left h ht.le]
  unfold fee Mixed.residual
  rw [label,if_pos hp,one_mul,div_mul_eq_mul_div, mul_div_assoc']
  have hd : 0 < 1 + Real.exp (f S (x i)) := by positivity
  rw [div_le_div_iff₀ hd ht, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw.le
  linarith [Real.add_one_le_exp (f S (x i)), mul_le_mul_of_nonneg_right hi ht.le]

theorem near_slope {S : State} {t : ℝ} (ht : 10^18 ≤ t) (he : sep (u S) = t)
    (hx : |(u S).1| ≤ (10001/10000)*t) (hw : -t/4 ≤ w S) (ha : t/2 ≤ a S) :
    slope S ≤ 0 := by
  have h1 : 1 ≤ t := by linarith
  have h0 : 0 < t := by linarith
  let j : Site := (⟨826,by decide⟩,⟨412,by decide⟩)
  have hpj : p j = 413 := by decide
  have hcj : c j = 1 := by decide
  have hj : j ∈ negatives (u S) := by
    apply (memN (i:=j) (u:=u S)).mpr
    refine ⟨?_,by rw [hpj,hcj]; decide⟩
    have hg : g (u S) j = w S + t := by
      rw [← he]
      simp only [g,gate,x,sep,w,input.2.2.2.2,hpj,hcj]
      norm_num
      ring
    linarith
  have hu : ∑ i ∈ positives (u S), weight eps i ≤ 1 := by
    conv_rhs => rw [← total_weight (by decide : 0 < L) eps]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      (weight_pos input.2.2.1 input.2.2.2.1.le i).le
  unfold slope
  rw [sub_nonpos]
  change (∑ i ∈ positives (u S), fee S i) ≤ ∑ i ∈ negatives (u S), fee S i
  calc
    _ ≤ ∑ i ∈ positives (u S), weight eps i * (800000000/t) :=
      sum_le_sum fun i hi => by
        have hp := ((memP (i:=i) (u:=u S)).mp hi).2
        exact tiny_fee h1 ha (near_gate h0 he hx hw hp) hp
    _ ≤ 800000000/t := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) hu
    _ ≤ 414 * unitFee := by
      apply le_trans (div_le_div_of_nonneg_left (by norm_num)
        (by norm_num : (0:ℝ) < 10^18) ht)
      norm_num [unitFee,L,eps]
    _ ≤ fee S j := neg_fee (by change 0 < a S; linarith) hj
    _ ≤ _ := single_le_sum (f:=fee S) (fun i _ =>
      mul_nonneg (res_pos input.2.2.1 input.2.2.2.1.le _ _).le (by positivity)) hj

end MAIS.CoinLine.Parity
