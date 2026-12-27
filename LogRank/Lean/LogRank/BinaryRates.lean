module

public import LogRank.QuadraticSeries

/-!
Use 1+z equal to a 2b-th root of two. The factor coming from
the quadratic remainder costs one bit per b dimensions after
the final power is taken.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

variable {z : ℝ} {b : ℕ}

theorem tuning (hb : 0 < b) :
    ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ (1+z)^(2*b) = 2 ∧ rate (z^2)^(b*(2*b)) ≤ 2 := by
  let d := 2*b
  have hd : 0 < d := by unfold d; omega
  let w := (2:ℝ)^((d:ℝ)⁻¹)
  let z := w-1
  have hz : 0 ≤ z := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by positivity))
  have he : (1+z)^d=2 := by
    rw [show 1+z=w by unfold z; ring]
    exact Real.rpow_inv_natCast_pow (by norm_num) hd.ne'
  have hs : (d:ℝ)*z ≤ 1 := by
    have ht := one_add_mul_le_pow (show -2 ≤ z by linarith) d
    rw [he] at ht
    linarith
  have hr : (d:ℝ) = 2*b := by unfold d; push_cast; rfl
  have hk : (2:ℝ) ≤ d := by exact_mod_cast (by unfold d; omega : 2 ≤ d)
  have hh : z < 1 := by nlinarith
  have ht := one_add_mul_le_pow (show -2 ≤ -(z^2) by nlinarith) (b*d)
  have hu := pow_le_pow_left₀ (by positivity) hs 2
  have ha : 1 ≤ 2*(1-z^2)^(b*d) := by
    rw [← sub_eq_add_neg] at ht
    push_cast at ht
    rw [hr] at ht hu
    linarith
  refine ⟨z,hz,hh,he,?_⟩
  change rate (z^2)^(b*d) ≤ 2
  rw [rate,inv_pow,inv_le_iff_one_le_mul₀ (pow_pos (by nlinarith : 0 < 1-z^2) _)]
  nlinarith

theorem rate_eq (hz : 0 ≤ z) (ht : z < 1) : rate z = (1+z)*rate (z^2) := by
  unfold rate
  have hn : 0 < 1-z^2 := by nlinarith
  have hp := sub_pos.mpr ht
  field_simp
  ring

theorem pay (hz : 0 ≤ z) (ht : z < 1)
    (he : (1+z)^(2*b)=2) (hq : rate (z^2)^(b*(2*b)) ≤ 2)
    {m n q : ℕ} (h : m+n ≤ b*q) :
    (rate z^m * rate (z^2)^n)^(2*b) ≤ (2:ℝ)^(m+q) := by
  have h₁ := rate_ge (sq_nonneg z) (show z^2 < 1 by nlinarith)
  have hl : (rate (z^2)^(m+n))^(2*b) ≤ (2:ℝ)^q := by
    rw [← pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (pow_nonneg (le_trans zero_le_one h₁) _) hq q)
    rw [← pow_mul,Nat.mul_right_comm b (2*b) q]
    exact pow_le_pow_right₀ h₁ (Nat.mul_le_mul_right _ h)
  rw [rate_eq hz ht,mul_pow (1+z) _ m,mul_assoc,← pow_add,mul_pow,← pow_mul,
    Nat.mul_comm m (2*b),pow_mul,he,pow_add 2 m]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end LogRank.Weighted
