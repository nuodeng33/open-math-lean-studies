module

public import LogRank.ChoiceTreePrice

/-! Any fixed exponent strictly below one quarter leaves a positive fraction of the available log rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

open ParityGrid (exponent exp_bounds)

theorem log_slack (hp : 4*p < q) (hr : 0 < r) (hk : k^q ≤ r^p) :
    2^(Nat.log 2 r/q)*k^4 ≤ r := by
  have hq : 0 < q := by omega
  have ht : (2^(Nat.log 2 r/q):ℕ)^q ≤ r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self _ hr.ne')
  apply (Nat.pow_le_pow_iff_left hq.ne').mp
  rw [mul_pow,← pow_mul k,mul_comm 4 q,pow_mul k]
  apply (Nat.mul_le_mul ht (Nat.pow_le_pow_left hk 4)).trans
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right hr (by omega)

theorem dyadic (hq : 0 < q) (hr : 1024*q ≤ Nat.log 2 r) :
    1024 ≤ Nat.log 2 r/q ∧ height r ≤ 2*q*(Nat.log 2 r/q) := by
  have hc := (Nat.le_div_iff_mul_le hq).mpr hr
  refine ⟨hc,?_⟩
  let m := Nat.log 2 r/q
  have hm : Nat.log 2 r < (m+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have hh : m+1 ≤ 2*m := by unfold m; omega
  apply (show height r ≤ (m+1)*q from hm).trans
  exact (Nat.mul_le_mul_right _ hh).trans_eq (by ring)

theorem scale_loss (hq : 0 < q) (hh : height r ≤ 2*q*ℓ) :
    ((height r:ℝ)/(4096*q))^exponent ≤ low ℓ := by
  have he : (height r:ℝ)/(4096*q) ≤ (ℓ:ℝ)/2048 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show (height r:ℝ) ≤ 2*q*ℓ from by exact_mod_cast hh]
  exact (Real.rpow_le_rpow (by positivity) he (zero_le_one.trans exp_bounds.1)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4))

end LogRank.ChoiceTree
