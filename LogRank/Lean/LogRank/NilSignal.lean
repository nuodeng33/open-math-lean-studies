module

public import LogRank.NilTube
public import LogRank.NilScales

/-! An exact two-valued signal with a quadratic vanishing relation on the whole cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable [Fintype Z] {n : ℕ} {L R a ε : ℝ} {f : ℝ → Key Z d → ℝ}

def raw (L a : ℝ) (v : Key Z d → ℝ) := dilate L (a • v)

def equation (a : ℝ) (n : ℕ) (f : ℝ → Key Z d → ℝ) (τ : ℝ) :=
  concat (a • f τ) (a • f τ) + (-(a*τ^n)) • (a • f τ)

omit [Fintype Z] in
theorem raw_degree {v : Key Z d → ℝ} (hv : DegreeLE v n) (L a : ℝ) :
    DegreeLE (raw L a v) n := by
  intro w hw
  rw [raw,dilate,Pi.smul_apply,hv w hw,smul_zero,mul_zero]

theorem raw_value (h : 1 ≤ L) (a : ℝ) (v : Key Z d → ℝ) :
    damp Z d L *ᵥ raw L a v = a • v := by
  funext w
  rw [raw,damp_apply,dilate,inv_mul_cancel_left₀ (pow_ne_zero _ (zero_lt_one.trans_le h).ne')]

theorem raw_bound {v : Key Z d → ℝ} (h : 1 ≤ L) (a : ℝ) (hv : DegreeLE v n) :
    en (raw L a v) ≤ (a*L^n)^2 * en v := by
  rw [en_sum,en_sum,Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [raw,dilate,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_comm (L^w.val.length),mul_pow,mul_pow,
    mul_pow]
  rcases le_or_gt w.val.length n with hw|hw
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ h hw) 2) (sq_nonneg _)) (sq_nonneg _)
  rw [hv w hw,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]

theorem equation_cont (a : ℝ) (n : ℕ) (hf : Continuous f) :
    Continuous (equation a n f) := by
  have hp := hf.const_smul a
  have hc : Continuous (fun τ : ℝ => -(a * τ^n)) :=
    (continuous_const.mul (continuous_id.pow n)).neg
  exact (continuous_concat hp hp).add (hc.smul hp)

theorem equation_initial [DecidableEq Z] (a : ℝ) (hn : 0 < n) (hd : n+n ≤ d)
    (hf : DegreeLE (f 0) n) (hp : reduce s (ordinary (f 0)) ^ 2 = 0) :
    reduce s (ordinary (equation a n f 0)) = 0 := by
  have hm : DegreeLE (a • f 0) n :=
    fun w hw => by rw [Pi.smul_apply,hf _ hw,smul_zero]
  rw [equation,zero_pow hn.ne',mul_zero,neg_zero,zero_smul,add_zero,ordinary_product hm hm hd,
    ← sq,ordinary_smul,map_pow,map_mul,mul_pow,hp,mul_zero]

end LogRank.NilTest
