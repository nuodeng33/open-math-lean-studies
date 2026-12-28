module

public import LogRank.ExactThreshold
public import LogRank.SquareDeep

/-! Numerical conditions for the short measurements at an arbitrary physical cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

variable {b k v d : ℕ}

theorem deep_room (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) (he : b = v^k) :
    2^limit (2*k) ≤ b := by
  have h : limit (2*k) ≤ 32768*k^2*k := by
    unfold limit
    apply (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left
      (show 2*k+1 ≤ 3*k by omega) 3)).trans
    nlinarith only [Nat.zero_le (k^3)]
  rw [he]
  exact (Nat.pow_le_pow_right (by decide) h).trans
    ((pow_mul 2 (32768*k^2) k).le.trans (Nat.pow_le_pow_left hv k))

theorem deep_base (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) :
    2*k ≤ v := by
  apply (Nat.lt_two_pow_self (n := 2*k)).le.trans
  apply le_trans _ hv
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [hk]

theorem deep_scale (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) (he : b = v^k) :
    2*(k:ℝ) ≤ (v:ℝ)^16 ∧ (2*(k:ℝ)/(v:ℝ)^16)^k ≤ precision b := by
  have h : 2*(k:ℝ) ≤ v := by exact_mod_cast deep_base hk hv
  have h₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := deep_base hk hv; omega)
  have h₀ := zero_lt_one.trans_le h₁
  refine ⟨h.trans (le_self_pow₀ h₁ (by decide)),?_⟩
  have ht : 2*(k:ℝ)/(v:ℝ)^16 ≤ 1/(v:ℝ)^8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ h₁
      (by decide : (8:ℕ) ≠ 0))) (by positivity : 0 ≤ (v:ℝ)^8)).trans
    rw [← pow_add]
  apply (pow_le_pow_left₀ (by positivity) ht k).trans
  rw [precision,he,Nat.cast_pow,div_pow,one_pow,← pow_mul,← pow_mul,Nat.mul_comm 8]

theorem deep_tail (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) (he : b = v^k)
    (hd : d+d+1 ≤ b) :
    ((d+d:ℕ):ℝ)+1 ≤ precision b^2 * (((v:ℝ)^16)^(2*k+1))^2 := by
  have hb : 2 ≤ b := le_trans (by decide) (room_base (deep_room hk hv he))
  have hp := b_pos hb
  have h₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := deep_base hk hv; omega)
  have hh : (b:ℝ)^16 ≤ ((v:ℝ)^16)^(2*k+1) := by
    rw [he,Nat.cast_pow,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ h₁ (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _))
  apply le_trans (by exact_mod_cast hd : ((d+d:ℕ):ℝ)+1 ≤ b)
  apply (le_self_pow₀ (b_one hb) (by decide : (16:ℕ) ≠ 0)).trans_eq
  rw [precision]
  field_simp

theorem deep_price (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) (he : b = v^k)
    (hd : d+d+1 ≤ b) :
    2^(10*(2*k)^3+30*(2*k)^2+10*(2*k)+40) * ((d:ℝ)+1) * precision b ≤
      ((b:ℝ)^2)⁻¹ ^ 2 := by
  have hb : 2 ≤ b := le_trans (by decide) (room_base (deep_room hk hv he))
  have hp := b_pos hb
  have hx : 10*(2*k)^3+30*(2*k)^2+10*(2*k)+40 ≤ limit (2*k) := by
    unfold limit
    nlinarith only [Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]
  have h₁ : (2:ℝ)^(10*(2*k)^3+30*(2*k)^2+10*(2*k)+40) ≤ b := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hx).trans (deep_room hk hv he)
  have h₂ : (d:ℝ)+1 ≤ b := by exact_mod_cast (show d+1 ≤ b by omega)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) hp.le)
    (p_pos hb).le).trans
  rw [precision]
  field_simp
  exact one_le_pow₀ (b_one hb)

end LogRank.Rounds
