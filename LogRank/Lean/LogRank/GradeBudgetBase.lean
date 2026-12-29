module

public import LogRank.ScaledPasses
public import LogRank.CutRankProbe

/-! Base and rank estimates with a polynomial lower bound on the auxiliary
parameter. None of these estimates needs the old cubic threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Real Jet Rounds
variable {k b v r a t : ℕ}
set_option exponentiation.threshold 70000

theorem budget_pow (hv : (2*k+2)^64 ≤ v) (hb : b = v^k)
    (ha : a ≤ 2*k+2) (ht : t ≤ 64*k) : a^t ≤ b := by
  rw [hb]
  apply (Nat.pow_le_pow_left ha t).trans
  apply (Nat.pow_le_pow_right (by omega : 0 < 2*k+2) ht).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left hv k

theorem budget_relax (hv : (2*k+2)^65536 ≤ v) : (2*k+2)^64 ≤ v :=
  (Nat.pow_le_pow_right (by omega : 0 < 2*k+2) (by decide : 64 ≤ 65536)).trans hv

theorem budget_v (hv : (2*k+2)^64 ≤ v) : 2*k+2 ≤ v :=
  (Nat.le_self_pow (by decide) _).trans hv

theorem budget_horizon (hv : (2*k+2)^64 ≤ v) : 2*k ≤ v :=
  (Nat.le_add_right _ 2).trans (budget_v hv)

theorem budget_param (hk : 1 ≤ k) (hb : b = v^k) : v ≤ b := by
  rw [hb]
  exact Nat.le_self_pow (by omega) _

theorem budget_base (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v) (hb : b = v^k) :
    32 ≤ b := budget_pow hv hb (by omega : 2 ≤ 2*k+2) (by omega : 5 ≤ 64*k)

theorem budget_four (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v) (hb : b = v^k) :
    4^(2*k) ≤ b := budget_pow hv hb (by omega) (by omega)

theorem budget_beta (hk : 1 ≤ k) : (1+(2*(k:ℝ))⁻¹)^(2*k) ≤ 4 := by
  have hp : 0 < 2*(k:ℝ) := by positivity
  have he : 1+(2*(k:ℝ))⁻¹ ≤ exp ((2*(k:ℝ))⁻¹) := by
    rw [add_comm]
    exact add_one_le_exp _
  apply (pow_le_pow_left₀ (by positivity) he (2*k)).trans
  rw [← exp_natCast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_inv_cancel₀ hp.ne']
  exact Compression.exp_unit_bound

theorem budget_rank (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v)
    (hb : b = v^k) (hr : r ≤ b^k) : RankRoom (r^2+r) (b^16) := by
  have h₁ := budget_base hk hv hb
  have h₂ : b ≤ b^16 := Nat.le_self_pow (by decide) _
  apply rankRoom_quadratic (by omega) (hr.trans (Nat.pow_le_pow_left h₂ _))
  have h₃ := Nat.pow_le_pow_left (budget_pow hv hb (by omega : 2 ≤ 2*k+2)
    (by omega : 64*k ≤ 64*k)) 16
  rw [← pow_mul] at h₃
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64*(2*k+4) ≤ 64*k*16)).trans h₃

theorem budget_width (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v)
    (hb : b = v^k) (hr : r ≤ b^k) : cutWidth (r^2+r) (b^16) ≤ b^(2*k+1028) := by
  have h₁ := budget_base hk hv hb
  have h₂ : 2 ≤ b := by omega
  have ha := Nat.mul_le_mul h₂ (quadratic_width h₂ hr)
  unfold cutWidth
  apply (Nat.mul_le_mul_right _ ha).trans
  rw [← pow_succ',← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem budget_charge (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v)
    (hb : b = v^k) (hr : r ≤ b^k) :
    1 + (↑(b^16):ℝ)^64 * log ((↑(r^2+r):ℝ)+1) ≤ (b:ℝ)^1027 := by
  have ht := (budget_v hv).trans (budget_param hk hb)
  have h₂ : 2 ≤ b := by omega
  have hlog := log_polynomial h₂ ht (by omega) (quadratic_width h₂ hr)
  rw [Nat.cast_add,Nat.cast_one] at hlog
  have hp : 2 ≤ (b:ℝ) := by exact_mod_cast h₂
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog
    (by positivity : (0:ℝ) ≤ (↑(b^16):ℝ)^64)))
  rw [Nat.cast_pow,← pow_mul,← pow_add,show 16*64+2 = 1026 by decide,
    pow_succ (b:ℝ) 1026]
  have he := one_le_pow₀ (n := 1026) (b_one h₂)
  linarith only [he,mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (b:ℝ)^1026)]

end LogRank.Grade
