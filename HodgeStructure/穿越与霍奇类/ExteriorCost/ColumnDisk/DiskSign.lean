import DiskTrace

namespace ColumnDisk

def signUnits (n : ℕ) := n + n*(n+1)/2

theorem sign_step (n : ℕ) : signUnits (n+1) = signUnits n + n+2 := by
  unfold signUnits
  have a : (n+1)*(n+1+1) = n*(n+1)+2*n+2 := by ring
  rw [a]
  omega

theorem split_parity (n : ℕ) :
    (signUnits (n+1)+signUnits n + signUnits 1 + n) % 2 = 0 := by
  have s : signUnits 1 = 2 := by rfl
  rw [sign_step,s]
  omega

theorem aw_sign {A : Type*} [Ring A] (n : ℕ) :
    (-1 : A) ^ (signUnits (n+1)+signUnits n+signUnits 1+n) = 1 := by
  have h := split_parity n
  set z := signUnits (n+1)+signUnits n+signUnits 1+n
  conv_lhs => rw [show z = 2*(z/2) by omega,pow_mul]
  simp

end ColumnDisk
