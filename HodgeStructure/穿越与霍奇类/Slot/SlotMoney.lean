import SlotSmall
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.GCD.Basic

noncomputable section
open Finset
namespace SlotCharge

theorem incidence {B J : Type} [Fintype B] [Fintype J] [DecidableEq J]
    (entries : B → Finset J) (g : J → ℕ) (q : J → ℝ) (w : ℝ)
    (hw : 0 ≤ w)
    (hb : ∀ j, ((univ.filter fun b => j ∈ entries b).card : ℝ) ≤ 16 * (g j:ℝ)^4)
    (hg : ∀ j, w * (g j:ℝ)^4 ≤ q j) :
    ∑ b, ((entries b).card:ℝ) * w ≤ 16 * ∑ j, q j := by
  have e (b : B) : ((entries b).card:ℝ) * w = ∑ j : J, if j ∈ entries b then w else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [e]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right (hb j) hw,hg j]

theorem gcdPay (u v : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : 0 < u) (hv : 0 < v) :
    t * (Nat.gcd u v : ℝ)^4 ≤ t * (u:ℝ)^2 * (v:ℝ)^2 := by
  have h1 : (Nat.gcd u v : ℝ) ≤ (u:ℝ) := by exact_mod_cast Nat.gcd_le_left v hu
  have h2 : (Nat.gcd u v : ℝ) ≤ (v:ℝ) := by exact_mod_cast Nat.gcd_le_right u hv
  calc
    _ = t*(Nat.gcd u v:ℝ)^2*(Nat.gcd u v:ℝ)^2 := by ring
    _ ≤ _ := by gcongr

variable {ι : Type}

inductive Slots (x : ι → ℝ) (z : ι → ι → ℝ) : Prop where
  | idle (hx : ∀ i, x i = 0) (hz : ∀ i j, 0 ≤ z i j)
  | active (w : ℝ) (t : ι → ℝ)
      (hw : 0 ≤ w) (ht : ∀ i, 1 ≤ t i)
      (hx : ∀ i, x i ≤ w * (t i-1)) (hz : ∀ i j, i ≠ j → z i j = w * (t i*t j))

theorem edges {x : ι → ℝ} {z : ι → ι → ℝ} (h : Slots x z) :
    ∀ i j, i ≠ j → x i + x j ≤ z i j := by
  intro i j he
  cases h with
  | idle hx hz =>
    rw [hx,hx,zero_add]
    exact hz i j
  | active w t hw ht hx hz =>
    have g := pairPay (a := t i-1) (b := t j-1) (x := t i) (y := t j)
      (by linarith [ht i]) (by linarith [ht j]) (by linarith) (by linarith)
    rw [hz i j he]
    linarith [hx i,hx j,mul_le_mul_of_nonneg_left g hw]

end SlotCharge
