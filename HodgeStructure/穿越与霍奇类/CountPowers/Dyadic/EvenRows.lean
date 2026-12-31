import DyadicScale

namespace DyadicBit

theorem oddResidue {m n : ℕ} (h : Odd n) : Odd (n % (2*m)) :=
  Nat.odd_iff.mpr ((Nat.mod_mul_right_mod n 2 m).trans (Nat.odd_iff.mp h))

theorem oddProduct {m k : ℕ} (hm : 2 ≤ m) (hk : Odd k) (hu : k < 2*m) (hne : k ≠ m) :
    ((m-1)*k) % (2*m) = if k < m then m-k else 3*m-k := by
  obtain ⟨a,hk⟩ := hk
  have eq : (m-1)*k + k = 2*m*a + m := by
    calc
      _ = ((m-1)+1)*k := by rw [add_mul,one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m),hk];ring
  by_cases h : k < m
  · rw [ite_eq_left h,show (m-1)*k = m-k+2*m*a by omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · have hp : 1 ≤ a := by omega
    have ha : 2*m*(a-1)+2*m = 2*m*a := by
      rw [← mul_add_one,Nat.sub_add_cancel hp]
    rw [ite_eq_right h,show (m-1)*k = 3*m-k+2*m*(a-1) by omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem halfProduct {m k : ℕ} (hm : 2 ≤ m) (hk : Odd k) : (m*k) % (2*m) = m := by
  obtain ⟨a,rfl⟩ := hk
  rw [show m*(2*a+1) = m+2*m*a by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

def fourTotal (m k : ℕ) : ℕ :=
  k + (m-1)*k % (2*m) + k + (m-1)*k % (2*m)

def threeTotal (m k : ℕ) : ℕ :=
  k + (m-1)*k % (2*m) + m*k % (2*m)

theorem sourceCounts {m k : ℕ} (hm : 2 ≤ m) (hk : Odd k) (hu : k < 2*m) (hne : k ≠ m) :
    (k < m ∧ fourTotal m k = 2*m ∧ threeTotal m k = 2*m) ∨
    (m < k ∧ fourTotal m k = 6*m ∧ threeTotal m k = 4*m) := by
  unfold fourTotal threeTotal
  rw [oddProduct hm hk hu hne,halfProduct hm hk]
  split <;> omega

def width (r : ℕ) : ℕ := 2^(r+1)
def half (r : ℕ) : ℕ := 4 * width r
def size (r : ℕ) : ℕ := 2 * half r

theorem dim (r : ℕ) : width r ≥ 2 := by
  unfold width
  rw [pow_succ]
  have := Nat.two_pow_pos r
  omega

theorem next (r : ℕ) : width (r+1) = 2*width r := pow_succ' 2 _

theorem halfNext (r : ℕ) : half (r+1) = size r := by
  unfold size half
  rw [next]
  ring

theorem sizeEight (r : ℕ) : size r % 8 = 0 := by
  unfold size half
  omega

theorem power (r : ℕ) : ∃ t : ℕ, 3^width r = 1 + half r + size r*t := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | succ r ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+width r*(1+2*t)^2,?_⟩
    rw [next,halfNext,show size (r+1) = 2 * size r by rw [size, halfNext],
      mul_comm 2 (width r),pow_mul,ht]
    unfold size half
    ring

theorem shiftPower (r n : ℕ) :
    3^(n+width r) % size r = (3^n % size r + half r) % size r := by
  obtain ⟨t,ht⟩ := power r
  have ho : Odd ((3:ℕ)^n) := Odd.pow (by decide : Odd (3:ℕ))
  obtain ⟨a,ha⟩ := ho
  rw [pow_add,ht,Nat.mod_add_mod]
  have h : 3^n*(1+half r+size r*t) = 3^n + half r + size r*(a+3^n*t) := by
    rw [ha]
    unfold size
    ring
  rw [h,Nat.add_mul_mod_self_left]

def bit (r j n : ℕ) : ℤ := if j * 3^n % size r < half r then 0 else 1
def word (r n : ℕ) : ℤ := bit r 1 n

theorem upperResidue (r n : ℕ) : n % size r < 2*half r :=
  Nat.mod_lt _ (by unfold size half;have := dim r;omega)

theorem anti (r : ℕ) : Opposite (2^(r+1)) (word r) := by
  intro n
  change bit r 1 (n+width r) = 1 - bit r 1 n
  unfold bit
  rw [one_mul,one_mul,shiftPower]
  have hh := upperResidue r (3^n)
  by_cases h : 3^n % size r < half r
  · rw [Nat.mod_eq_of_lt (by unfold size at *; omega)]
    split <;> omega
  · have he : 3^n % size r + half r = (3^n % size r - half r) + size r := by
      unfold size at *
      omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by unfold size at *; omega)]
    split <;> omega

end DyadicBit
