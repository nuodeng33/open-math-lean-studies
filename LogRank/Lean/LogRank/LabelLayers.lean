module

public import LogRank.LabelSampling

/-! Explicit layer count takes only an integer binary logarithm.
It is chosen after the total order N. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p : ℕ}

def copies (N t : ℕ) := 4*(Nat.log 2 N/t+1)

theorem copies_bounds (N : ℕ) (ht : 0 < t) :
    4*height N ≤ copies N t * t ∧
    copies N t * t ≤ 4*(Nat.log 2 N+t) := by
  have hl : Nat.log 2 N < (Nat.log 2 N/t+1)*t :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have hu := Nat.div_mul_le_self (Nat.log 2 N) t
  rw [copies,Nat.mul_assoc,height]
  constructor
  · exact Nat.mul_le_mul_left 4 hl
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hu _)

theorem copies_price (N : ℕ) (ht : 2 ≤ t) :
    (N:ℝ)^(2*t)*(fee t ^ t)^copies N t < 1 := by
  let p := copies N t
  have hh := (copies_bounds N (show 0 < t by omega)).1
  have hx : 2*height N ≤ (t-1)*p := by
    have hk := Nat.mul_le_mul_left (copies N t) ht
    unfold p
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm t]
    omega
  have hu : (N:ℝ)^(2*t) < (2:ℝ)^((t-1)*t*p) := by
    have hm : (N:ℝ) < 2^(height N) := by exact_mod_cast lt_two_height N
    apply (pow_lt_pow_left₀ hm (by positivity) (by omega : 2*t ≠ 0)).trans_le
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    exact (le_of_eq (by ring : height N * (2*t) = (2*height N)*t)).trans
      ((Nat.mul_le_mul_right t hx).trans_eq (by ring))
  have he : fee t = ((2:ℝ)^(t-1))⁻¹ := by
    unfold fee
    conv_lhs => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ t),pow_succ]
    field_simp
  rw [he,inv_pow,inv_pow,← pow_mul (2:ℝ),← pow_mul (2:ℝ),← div_eq_mul_inv]
  exact (div_lt_one (by positivity)).mpr hu

def width (n : ℕ) := 3^n*(n+1)

theorem width_bounds (hn : 0 < n) : 2 ≤ width n ∧ width n ≤ 2^(3*n) := by
  constructor
  · exact (by omega : 2 ≤ n+1).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^n))
  have hh : n+1 ≤ 2^n := (Nat.succ_le_of_lt (lt_two_height n)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.log_lt_self _ hn.ne'))
  have he : 3^n ≤ 2^(2*n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) n
  exact (Nat.mul_le_mul he hh).trans_eq (by rw [← pow_add,show 2*n+n=3*n by omega])

theorem label_graph (N : ℕ) (hn : 0 < n) :
    ExampleAt N (2*width n) (unitRank n (alphabet n (width n) (n+1)) ^ copies N (width n)) :=
  construct rfl (by unfold width; positivity) le_rfl (copies_price N (width_bounds hn).1)

end LogRank.FourTree
