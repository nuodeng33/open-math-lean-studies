module

public import LogRank.KernelMenu

/-! A uniform polynomial bound on the number of communication bits
charged for the implicit family. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
variable {r g H d p : ℕ}

theorem kernel_budget (hr : height r ≤ H) (hg : g ≤ H) (hd : d ≤ 2^H) (hp : p ≤ H) :
    kernelCost r g (64*H^3) d p < 2^(64*H^3) := by
  have hh := (height_pos r).trans_le hr
  have hr' : r+1 ≤ 2^H :=
    (lt_two_height r).trans_le (Nat.pow_le_pow_right (by decide) hr)
  have hh' : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hh
  have hk : 2*(64*H^3) ≤ 2^(10*H) := by
    calc
      _ = 2^7 * H^3 := by ring
      _ ≤ 2^7 * (2^H)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(7+H*3) := by rw [← pow_mul,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 4*(r+1)+1 ≤ 2^(4*H) := by
    calc
      _ ≤ 2^3*2^H := by omega
      _ = 2^(3+H) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : kernelPower r g (64*H^3) ≤ 2^(27*H^2) := by
    unfold kernelPower
    apply (Nat.mul_le_mul (Nat.mul_le_mul hk hr') (Nat.pow_le_pow_left hx (4*g))).trans
    rw [← pow_mul,← pow_add,← pow_add]
    have hhx : 4*H*(4*g) ≤ 16*H^2 :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hg)).trans_eq (by ring)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd' : 2*d ≤ 2^(H+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hd
  have hl : kernelPower r g (64*H^3) * (r*(2*d)) ≤ 2^(30*H^2) := by
    apply (Nat.mul_le_mul hm (Nat.mul_le_mul ((Nat.le_succ r).trans hr') hd')).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : kernelPower r g (64*H^3) * (r*(2*d)) + 1 ≤ 2^(31*H^2) :=
    (Nat.add_le_add_right hl 1).trans
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hc p)
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have he : 0 < H^3 := pow_pos hh 3
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hp)
  rw [show 31*H^2*H = 31*H^3 by ring]
  omega

end LogRank
