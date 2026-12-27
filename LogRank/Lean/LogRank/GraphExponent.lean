module

public import LogRank.LogCliqueUpper

/-! Quantitative form for rational powers below log base three
of three halves. Work directly with integer exponents. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

open Filter
variable {v : ℕ}

theorem beats_polynomial {x y : ℕ} (hx : 0 < x) (hy : x < y) (a k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ≤ n → a*n^k*x^n ≤ y^n := by
  have hxy : (1:ℝ) < (y:ℝ)/x := (one_lt_div (by positivity)).mpr (by exact_mod_cast hy)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k hxy).const_mul (a:ℝ)
  rw [mul_zero] at h
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨m+1,Nat.succ_pos _,fun n hn => ?_⟩
  have hpos := hx.trans hy
  have hh : (a:ℝ)*((n:ℝ)^k/(y/x:ℝ)^n) < 1 := hm n (by omega)
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity),lt_div_iff₀ (by positivity)] at hh
  exact_mod_cast hh.le

theorem depth_growth (h : 2^v*3^u < 3^v) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ≤ n →
      (224*2^n)^v * forbidden (n+1)^u ≤ (3^n)^v := by
  obtain ⟨m,hm,he⟩ := beats_polynomial (by positivity) h (224^v*18^u) u
  refine ⟨m,hm,fun n hn => ?_⟩
  have ht : forbidden (n+1) ≤ (18*n)*3^n := by
    have hh := hm.trans_le hn
    rw [forbidden,width,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (3^n) hh]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht u)).trans
  rw [mul_pow,mul_pow (18*n),mul_pow 18,← pow_mul (2:ℕ),Nat.mul_comm n v,
    pow_mul (2:ℕ),← pow_mul (3:ℕ) n u,Nat.mul_comm n u,pow_mul (3:ℕ) u,
    ← pow_mul (3:ℕ) n v,Nat.mul_comm n v,pow_mul (3:ℕ) v]
  have hb := he n hn
  rw [mul_pow (2^v)] at hb
  exact (le_of_eq (by ring)).trans hb

def inverseRate (n : ℕ) := 3^n/(112*2^n)

theorem sharpen_rate (hv : 0 < v)
    (he : (224*2^n)^v * forbidden (n+1)^u ≤ (3^n)^v) :
    forbidden (n+1)^u ≤ (inverseRate n)^v := by
  have h₀ : 1 ≤ forbidden (n+1)^u := one_le_pow₀
    (show 0 < forbidden (n+1) from (Nat.zero_lt_succ n).trans (forbidden_ge _))
  have h₁ : 224*2^n ≤ 3^n := (Nat.pow_le_pow_iff_left hv.ne').mp
    ((Nat.le_mul_of_pos_right _ h₀).trans he)
  have ht : 3^n < (inverseRate n + 1)*(112*2^n) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 112*2^n)).mp (Nat.lt_succ_self _)
  have hu : 3^n ≤ 224*2^n * inverseRate n := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (inverseRate n)] at ht
    nlinarith only [ht,h₁]
  have hx := he.trans (Nat.pow_le_pow_left hu v)
  rw [mul_pow (224*2^n)] at hx
  exact Nat.le_of_mul_le_mul_left hx (by positivity)

end LogRank.FourTree
