module

public import SignBudget.Rate

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

namespace Rate

def firstCost (ε : ℝ) (L : ℕ) :=
  sInf {m : ℕ | E m ((2:ℝ)^L)⁻¹ ≤ ε}

theorem choose_precision {ε : ℝ} (h : 0 < ε) : ∃ j, target j < ε := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one h (by norm_num : (2:ℝ)⁻¹ < 1)
  refine ⟨j,lt_of_le_of_lt ?_ hj⟩
  unfold target
  rw [inv_pow,inv_le_inv₀ (by positivity) (by positivity)]
  have : j < 7^j := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem firstCost_upper (L j : ℕ) {ε : ℝ} (he : target j ≤ ε) :
    firstCost ε L ≤ cost L + 4*j :=
  Nat.sInf_le ((high_precision L j le_rfl le_rfl).trans he)

theorem firstCost_lower {ε : ℝ} (he : 0 < ε) {k L : ℕ}
    (hk : ((2:ℝ)^k)⁻¹ ≤ 1-ε) (hl : 0 < L) :
    L ≤ firstCost ε L + k + 1 := by
  obtain ⟨j,hj⟩ := choose_precision he
  have hm : E (firstCost ε L) ((2:ℝ)^L)⁻¹ ≤ ε :=
    Nat.sInf_mem (s := {m : ℕ | E m ((2:ℝ)^L)⁻¹ ≤ ε})
      ⟨_,(high_precision L j le_rfl le_rfl).trans hj.le⟩
  have hL : 1 < (2:ℝ)^L := one_lt_pow₀ (by norm_num) hl.ne'
  have h := gain_upper (firstCost ε L) (by positivity : 0 < ((2:ℝ)^L)⁻¹)
    (inv_lt_one_of_one_lt₀ hL)
  have hf := hk.trans ((sub_le_sub_left hm 1).trans h)
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
  rw [pow_succ,pow_add]
  field_simp at hf
  linarith

theorem cost_ratio (j : ℕ) :
    Tendsto (fun L : ℕ => (↑(cost L + 4*j) : ℝ) / L) atTop (𝓝 1) := by
  let b (L : ℕ) := Nat.clog 2 (L+1)
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (2^n)] with L hL
    have t : L+1 ≤ 2^b L := Nat.le_pow_clog (by decide) _
    exact (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp (by omega)
  have hlow (L : ℕ) (hl : 0 < L) : 2^b L ≤ 2*L := by
    have e := Nat.pow_pred_clog_lt_self 2 (show 1 < L+1 by omega)
    have p : 0 < b L := Nat.clog_pos (by decide) (by omega)
    change 2^(b L).pred < L+1 at e
    have q := pow_succ' 2 (b L).pred
    rw [show (b L).pred + 1 = b L from Nat.succ_pred_eq_of_pos p] at q
    omega
  have hdelay (L : ℕ) : delay L ≤ 2*b L+14 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have e : 4*b L+18 ≤ 2^(b L + 5) := by
      rw [pow_add]
      have := Nat.lt_two_pow_self (n := b L)
      norm_num
      omega
    have h := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left e 2)
    rw [← pow_mul,show (16:ℕ) = 2^4 by decide,←pow_add] at h
    rw [show 2*b L+14=4+(b L+5)*2 by omega]
    exact h
  have hh (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^k / 2^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num)
  have hup : Tendsto (fun n : ℕ =>
      2*(4*(2*(n:ℝ)+14)^2+57*(2*(n:ℝ)+14)+124+4*j)/2^n) atTop (𝓝 0) := by
    have h := ((hh 2).const_mul 32).add (((hh 1).const_mul 676).add
      ((hh 0).const_mul (3412+8*(j:ℝ))))
    simp only [mul_zero,add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    ring
  have hL : Tendsto (fun L : ℕ => (↑(cost L + 4*j) : ℝ) / L - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hup.comp hb)
    filter_upwards [eventually_gt_atTop 0] with L hl
    have hL : 0 < (L:ℝ) := by exact_mod_cast hl
    rw [Real.norm_eq_abs]
    change |(↑(cost L+4*j):ℝ)/L - 1| ≤
      2*(4*(2*(b L:ℝ)+14)^2+57*(2*(b L:ℝ)+14)+124+4*j)/2^b L
    unfold cost
    push_cast
    rw [div_sub_one hL.ne']
    have eq : (L:ℝ)+4*(delay L:ℝ)^2+57*delay L+124+4*j-L =
        4*(delay L:ℝ)^2+57*delay L+124+4*j := by ring
    rw [eq,abs_of_nonneg (by positivity),div_le_div_iff₀ hL (by positivity)]
    have h₀ : (delay L : ℝ) ≤ 2*(b L:ℝ)+14 := by exact_mod_cast hdelay L
    have h₁ : (2:ℝ)^b L ≤ 2*L := by exact_mod_cast hlow L hl
    rw [mul_assoc, mul_left_comm (2:ℝ)]
    gcongr
  simpa using hL.add_const 1

/-- For any fixed error tolerance in (0,1), shrinking the gap to 2^-L
requires asymptotically one product per bit. -/
theorem one_per_bit {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun L : ℕ => (firstCost ε L : ℝ) / L) atTop (𝓝 1) := by
  obtain ⟨j,hj⟩ := choose_precision he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr he') (by norm_num : (2:ℝ)⁻¹ < 1)
  rw [inv_pow] at hk
  have hl : Tendsto (fun L : ℕ => 1-((k:ℝ)+1)/L) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).sub
      ((tendsto_const_nhds (x := (k:ℝ)+1)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (cost_ratio j) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have h : (L:ℝ) ≤ (firstCost ε L:ℝ) + k + 1 :=
      by exact_mod_cast firstCost_lower he hk.le hL
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith
  · filter_upwards with L
    exact div_le_div_of_nonneg_right (by exact_mod_cast firstCost_upper L j hj.le)
      (Nat.cast_nonneg _)

end Rate
end SignBudget
