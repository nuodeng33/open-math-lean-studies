module

public import LogRank.PairPowers

/-! Real-valued costs in the dyadic dimension descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


def replication (n j : ℕ) := n*2^j
def quota (d b : ℝ) (n j : ℕ) := (d^256 / b^(10*j))^(replication n j)

theorem replication_add (n j : ℕ) :
    replication n (j+1) = replication n j + replication n j := by
  rw [replication,replication,pow_succ,← Nat.mul_assoc,Nat.mul_two]

theorem quota_initial (d b : ℝ) (n : ℕ) : quota d b n 0 = d^(256*n) := by
  simp [quota,replication,pow_mul]

theorem quota_positive (h : 0 < d) (hb : 0 < b) (n j : ℕ) :
    0 < quota d b n j := by unfold quota; positivity

theorem quota_change (d b : ℝ) (n j : ℕ) (hb : 0 < b) :
    (quota d b n j / (1/b^(replication n j)))^2 *
      (1/b^(22*replication n j)) = quota d b n (j+1) := by
  let p := replication n j
  rw [quota,quota,replication_add,Nat.mul_succ,pow_add b,pow_add,
    div_pow _ _ p,div_pow _ _ p,mul_pow,Nat.mul_comm 22,pow_mul b _ 22]
  rw [show (b^10)^p = (b^p)^10 by rw [← pow_mul,← pow_mul,mul_comm 10]]
  field_simp
  ring

theorem quota_final {j : ℕ} (hb : 8 ≤ b) (hn : 0 < n)
    (hj : 0 < j) (hc : d^256 ≤ b^(9*j)) : quota d b n j ≤ 1/8 := by
  have hb' : 0 < b := by linarith
  have hp : 0 < replication n j := by unfold replication; positivity
  have hi : d^256 / b^(10*j) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_trans hc
    rw [show 10*j = 9*j+j by omega,pow_add]
    have hx : 8 ≤ b^j := hb.trans (le_self_pow₀ (by linarith : 1 ≤ b) hj.ne')
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ b^(9*j))]
  rw [quota]
  apply (pow_le_pow_left₀ (by positivity) hi _).trans
  simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
    (show 1 ≤ replication n j from hp)

def tolerance (n j : ℕ) : ℝ := 32^j/2^n

theorem tolerance_step (n j : ℕ) (hb : 2 ≤ b) :
    2 * (2/2^replication n j) + 8 * (tolerance n j + 1/b^replication n j) ≤
      tolerance n (j+1) := by
  have hp : n ≤ replication n j := Nat.le_mul_of_pos_right _ (by positivity)
  have ht : 1/(2:ℝ)^replication n j ≤ tolerance n j :=
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^n)
      (pow_le_pow_right₀ (by norm_num) hp)).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 32)) (by positivity))
  have hu : 1/b^replication n j ≤ 1/(2:ℝ)^replication n j :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hb _)
  unfold tolerance at *
  rw [pow_succ (32:ℝ)]
  have h0 : 0 ≤ (32:ℝ)^j/2^n := by positivity
  simp only [div_eq_mul_inv,one_mul] at ht hu h0 ⊢
  linarith only [ht,hu,h0]

theorem tolerance_final {j : ℕ} (hn : 5*j+3 ≤ n) : tolerance n j ≤ 1/8 := by
  rw [tolerance,div_le_iff₀ (by positivity)]
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  rw [pow_add,pow_mul] at h
  norm_num at h
  linarith only [h]

end LogRank.Compression
