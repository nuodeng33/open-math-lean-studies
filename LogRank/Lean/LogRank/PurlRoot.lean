module

public import LogRank.PurlWidth

/-! The positive real root controls both real scales needed by the inverse. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Real
variable {n s : ℕ} {c : ℝ}

private theorem root_bound (hn : 8 ≤ n) (hc : (2:ℝ)^(2^40*n) ≤ c) :
    (2:ℝ)^6400 ≤ c ∧ 2^400*((n:ℝ)+1)^6 ≤ c ∧ 2*(size n:ℝ) ≤ c := by
  have h₁ : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  refine ⟨(pow_le_pow_right₀ (by norm_num) (by omega : 6400 ≤ 2^40*n)).trans hc,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 6)
      (by positivity : (0:ℝ) ≤ 2^400)).trans
    rw [← pow_mul,← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans hc
  · have h₂ : (n:ℝ) ≤ (2:ℝ)^n := (le_add_of_nonneg_right zero_le_one).trans h₁
    have he : 2*(size n:ℝ) = 2^10*(n:ℝ)^2 := by unfold size; push_cast; ring
    rw [he]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2)
      (by positivity : (0:ℝ) ≤ 2^10)).trans
    rw [← pow_mul,← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans hc

theorem purl_root (hn : 8 ≤ n) (hs : 2^(2^40*n^2) ≤ s) :
    ∃ c : ℝ, c^n = (s:ℝ) ∧ (2:ℝ)^6400 ≤ c ∧
      2^400*((n:ℝ)+1)^6 ≤ c ∧ 2*(size n:ℝ) ≤ c := by
  let c := (s:ℝ)^((1:ℝ)/n)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hroot : c^n = (s:ℝ) := by
    unfold c
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg s),one_div,inv_mul_cancel₀ hn',Real.rpow_one]
  refine ⟨c,hroot,root_bound hn ?_⟩
  apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by unfold c; positivity)
  rw [hroot,← pow_mul, Nat.mul_assoc,← sq n]
  exact_mod_cast hs

end LogRank.Oriole
