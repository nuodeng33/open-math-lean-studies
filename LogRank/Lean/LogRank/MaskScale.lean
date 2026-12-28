module

public import LogRank.SparseMaskProtocol

/-! Explicit arithmetic for a common budget. The logarithm of the
sampled table size is polynomial in the budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {u d r a : ℕ}

def screen (u : ℕ) := 32768 * u^5

theorem screen_pos (h : 0 < u) : 0 < screen u := by unfold screen; positivity

theorem rep_cost (h : 0 < u) :
    32 ≤ (1 + 4 * ((4*(u:ℝ))⁻¹))^(5*u) := by
  have hu : 0 < (u:ℝ) := by exact_mod_cast h
  have hh : (2:ℝ) ≤ (1+4*((4*(u:ℝ))⁻¹))^u := by
    apply le_trans _ (one_add_mul_le_pow
      (by linarith [show 0 < 4*((4*(u:ℝ))⁻¹) by positivity] : -2 ≤ 4*((4*(u:ℝ))⁻¹)) u)
    field_simp
    norm_num
  rw [Nat.mul_comm 5 u,pow_mul]
  exact (show (32:ℝ) = 2^5 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hh 5)

theorem cap_height (h : a ≤ 2^u) : height (a+1) ≤ u+2 := by
  apply (height_succ _).trans
  have hh := height_mono h
  unfold height at hh
  rw [Nat.log_pow (by decide : 1 < 2)] at hh
  exact Nat.succ_le_succ hh

theorem price_dimension (hu : 32 ≤ u) (ha : a ≤ 2^u) :
    dimension a (40*u^2) ≤ 360*u^3 := by
  unfold dimension
  have h := Nat.mul_le_mul_left (40*u^2) (cap_height ha)
  have hs : 32*u^2 ≤ u^3 := by
    rw [pow_succ u 2,mul_comm 32]; exact Nat.mul_le_mul_left _ hu
  have h₃ : 2 ≤ u^3 := by
    exact le_trans (by decide : 2 ≤ (32:ℕ)^3) (Nat.pow_le_pow_left hu _)
  linarith only [h,hs,h₃]

theorem screen_price (hu : 32 ≤ u) (ha : a ≤ 2^u) :
    budget a (40*u^2) (2^(8*u)) * 2^(8*u) < 2^screen u := by
  have hp : 0 < u := by omega
  have hm : height (2^(8*u)+1) ≤ 9*u :=
    (cap_height (a := 2^(8*u)) (u := 8*u) le_rfl).trans (by omega)
  have hh : 2^(8*u)+1 ≤ 2^(9*u) := (lt_two_height _).le.trans
    (Nat.pow_le_pow_right (by decide) hm)
  unfold budget priceWords
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have hv := Nat.mul_le_mul_left (9*u)
    (Nat.add_le_add_right (Nat.mul_le_mul hm (price_dimension hu ha)) 1)
  have hs : u ≤ u^5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 5)
  unfold screen
  linarith only [hv,hs,hp]

theorem screen_width (hu : 32 ≤ u) : 2^(8*u) ≤ 2^screen u := by
  apply Nat.pow_le_pow_right (by decide)
  have hs : u ≤ u^5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 1 ≤ 5)
  unfold screen
  omega

theorem width_ok (hu : 32 ≤ u) (hr : height r ≤ u) :
    4*2^u*Grid.side (2*r) (screen u) ≤ 2^(8*u) := by
  have hh : r ≤ 2^u := (lt_two_height _).le.trans (Nat.pow_le_pow_right (by decide) hr)
  have hz : u^5 ≤ (2^u)^5 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 5
  calc
    _ = 2^22*2^u*r*u^5 := by unfold Grid.side screen; ring
    _ ≤ 2^22*2^u*2^u*(2^u)^5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hz
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem task_bits (hu : 32 ≤ u) (hr : height r ≤ u) :
    Grid.bits r (screen u) ≤ 2^21 * u^7 := by
  have hp : 0 < u := by omega
  have hv : 2+height r ≤ 3*u := by omega
  have h₁ : height r*((2+height r)*(16*screen u)) ≤ u*(3*u*(16*screen u)) :=
    Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hv)
  have h₂ : height r * height r ≤ u^7 :=
    (Nat.mul_le_mul hr hr).trans (by rw [← sq]; exact Nat.pow_le_pow_right hp (by decide))
  have h₃ : height r ≤ u^7 := hr.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 7))
  have h₄ : 1 ≤ u^7 := Nat.one_le_pow _ _ hp
  unfold Grid.bits Grid.stepBits Grid.price screen
  unfold screen at h₁
  linarith only [h₁,h₂,h₃,h₄]

end LogRank.Angle
