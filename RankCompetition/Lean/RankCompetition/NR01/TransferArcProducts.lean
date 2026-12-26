module

public import RankCompetition.NR01.TransferArcGain

/-! The normalized companion on the closing diagonal is too
small to balance the alternating product along a half circle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc

variable {n : ℕ} {I : Type*} {x : ℝ}

lemma product_lower (hn : 3 ≤ n) (S : Finset I) (f : I → ℝ)
    (h : ∀ i ∈ S, theta n ≤ f i)
    (hs : ∑ i ∈ S, (f i+theta n) ≤ x-theta n) (hx : x ≤ π) :
    cos ((x-theta n)/2)^2 ≤ ∏ i ∈ S, gain n (f i) := by
  have hθ := positive_step (n := n) (by omega)
  have hp (i) (hi : i ∈ S) : 0 ≤ f i+theta n := add_nonneg (hθ.le.trans (h i hi)) hθ.le
  have hd (i) (hi : i ∈ S) : f i+theta n < π :=
    ((single_le_sum hp hi).trans hs).trans_lt (by linarith)
  let g := fun i => (f i+theta n)/2
  have hu : ∑ i ∈ S, g i ≤ (x-theta n)/2 := by
    unfold g
    rw [← sum_div]
    linarith
  have hl (i) (hi : i ∈ S) : 0 ≤ g i := div_nonneg (hp _ hi) zero_le_two
  have ht := sum_nonneg hl
  have hm : 0 ≤ cos ((x-theta n)/2) := cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  have he := cos_le_cos_of_nonneg_of_le_pi ht (by linarith) hu
  have hw := he.trans (cos_product S g hl (by linarith))
  have hv := pow_le_pow_left₀ hm hw 2
  rw [← prod_pow] at hv
  exact hv.trans (prod_le_prod₀ (fun _ _ => sq_nonneg _)
    (fun i hi => (gain_lower hn (h i hi) (hd i hi)).2))

theorem closing (hn : 3 ≤ n) (S T : Finset I) (f g : I → ℝ)
    (hs : S.Nonempty) (ht : T.card = S.card + 1)
    (hf : ∀ i ∈ S, 3*theta n ≤ f i) (hg : ∀ i ∈ T, 3*theta n ≤ g i)
    (he : x = (∑ i ∈ S, f i) + ∑ i ∈ T, g i) (hx : x ≤ π) :
    gain n x * (∏ i ∈ S, gain n (f i)) < ∏ i ∈ T, gain n (g i) := by
  have hθ := positive_step (n := n) (by omega)
  have h₁ : (S.card:ℝ) * (3*theta n) ≤ ∑ i ∈ S, f i := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf
  have h₂ : (T.card:ℝ) * (3*theta n) ≤ ∑ i ∈ T, g i := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hg
  have ha : 1 ≤ (S.card:ℝ) := by exact_mod_cast (show 1 ≤ S.card from card_pos.mpr hs)
  have hb := mul_le_mul_of_nonneg_right ha hθ.le
  rw [ht,Nat.cast_add,Nat.cast_one] at h₂
  have h₃ : ∑ i ∈ T, (g i+theta n) ≤ x-theta n := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,ht,Nat.cast_add,Nat.cast_one]
    linarith
  have hu := product_lower hn T g (fun i hi => by linarith [hg i hi]) h₃ hx
  have hf' (i) (hi : i ∈ S) : theta n ≤ f i := by linarith [hf i hi]
  have hh (i) (hi : i ∈ S) : f i+theta n < π := by
    have hl (j) (hj : j ∈ S) : 0 ≤ f j := hθ.le.trans (hf' j hj)
    have := single_le_sum hl hi
    linarith
  have hp (i) (hi : i ∈ S) : 0 < gain n (f i) := by
    obtain ⟨hp,hq⟩ := gain_lower hn (hf' i hi) (hh i hi)
    exact hp.trans_le hq
  have hl : ∏ i ∈ S, gain n (f i) ≤ 1 := prod_le_one₀ (fun i hi => (hp i hi).le)
    (fun i hi => gain_le hn (hf' i hi) (by linarith [hh i hi]))
  have hu' := gain_upper (x := x) hn (by linarith) hx
  exact (mul_lt_mul_of_pos_right hu' (prod_pos hp)).trans_le
    ((mul_le_of_le_one_right (sq_nonneg _) hl).trans hu)

end RankCompetition.NR01.Transfer.Arc
