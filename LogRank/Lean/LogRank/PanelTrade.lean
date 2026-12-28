module

public import LogRank.PanelLower

/-! One budget controls the global correction and all local ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


variable {p k d : ℕ} {g : Indexed n (2^m) → Indexed n (2^m) → Bool}

theorem rank_height {K R : ℕ} (hk : K ≤ 2^p) (hr : R ≤ 2^p) :
    height (2*(K+1)*(R+1)) ≤ 2*p+4 := by
  have h₀ : 0 < (2:ℕ)^p := Nat.two_pow_pos p
  have hk' : K+1 ≤ 2^(p+1) := by rw [pow_succ]; omega
  have hr' : R+1 ≤ 2^(p+1) := by rw [pow_succ]; omega
  have he : 2*(K+1)*(R+1) ≤ 2^(2*p+3) := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk') hr').trans
    rw [← pow_succ',← pow_add,show p+1+1+(p+1) = 2*p+3 by omega]
  apply (height_mono he).trans
  rw [height,Nat.log_pow (by decide : 1 < 2)]

theorem room (hp : 0 < p) (hm : 2097152*p ≤ m) (hk : k ≤ 2^p) :
    m*m/2 + m*2 + panelBudget m k (2^p) ≤ m*m := by
  have hl : 2*p+4 ≤ 6*p := by omega
  have hh := Nat.mul_le_mul_left (131328*m+2) ((rank_height hk le_rfl).trans hl)
  have h₀ := Nat.mul_le_mul_left m hm
  unfold panelBudget
  rw [Nat.mul_left_comm m 2097152 p] at h₀
  have hh' : (131328*m+2)*(6*p) = 787968*(m*p)+12*p := by ring
  rw [hh'] at hh
  have := Nat.le_mul_of_pos_right m hp
  omega

theorem room_alphabet (hp : 0 < p) (hm : 2097152*p ≤ m) : 2^p + 1 < 2^m := by
  have hl := Nat.pow_lt_pow_right (by decide : 1 < 2) (show p+1 < m by omega)
  rw [pow_succ] at hl
  have := Nat.two_pow_pos p
  omega

theorem many_panels (B : Board n) (hn : n = 64*m) (hp : 0 < p) (hm : 2097152*p ≤ m)
    (hg : (bitMatrix g).rank ≤ 2^p) (b : Bool) (hk : k ≤ 2^p)
    (hc : Panels.Family (noisy B g) b d k) :
    2^(m*m/2) ≤ d := by
  have h := panel_cost B hn (by omega) hg (room_alphabet hp hm) b hc
  by_contra! hd
  apply h.not_gt
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right hd (by positivity)) (by positivity))
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (room hp hm hk)

end LogRank.BlockLift
