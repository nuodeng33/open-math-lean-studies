import MAISO4Polynomial
import Mathlib.Algebra.Ring.GeomSum
/-! # Carry-free guarded fields
The high bit of every packed coefficient survives subtraction precisely
when that coefficient does not decrease. The implication used below
needs only an upper bound on each polynomial's *total* mass. -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack

def Gd : ℕ := 2^255
def Wd : ℕ := 2^253
def mask (n : ℕ) := ((1 <<< (n*256))-1)/(B-1)*Gd

theorem guard : 2*Gd = B ∧ 8*Wd = B ∧ 4*Wd = Gd ∧ 4 ≤ B := by decide +kernel

theorem mask_formula (n : ℕ) : mask n = (∑ i ∈ Finset.range n, B^i) * Gd := by
  rw [Nat.geomSum_eq (by have := guard; omega : 2 ≤ B)]
  unfold mask
  rw [Nat.shiftLeft_eq,one_mul, Nat.mul_comm n, pow_mul]
  rfl

theorem mask_succ (n : ℕ) : mask (n+1) = mask n + Gd*B^n := by
  rw [mask_formula,mask_formula,Finset.sum_range_succ]
  ring

theorem mask_small (i : ℕ) : 3*mask i < 2*B^i := by
  have hB := guard
  induction i with
  | zero => rw [mask_formula]; simp
  | succ i ih =>
    rw [mask_succ,pow_succ]
    have hb := Nat.mul_le_mul_right (B^i) hB.2.2.2
    have he := congrArg (· * B^i) hB.1
    dsimp only at he
    nlinarith only [ih,hb,he]

theorem mask_split {i n : ℕ} (h : i < n) :
    ∃ j, mask n = B^(i+1)*j + (Gd*B^i + mask i) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0,by rw [mask_succ]; ring⟩
  | succ n hn ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j+Gd*B^(n-(i+1)),?_⟩
    rw [mask_succ,hj]
    nth_rw 1 [show Gd*B^n = Gd*(B^(i+1)*B^(n-(i+1))) by rw [←pow_add,Nat.add_sub_of_le hn]]
    ring

theorem mask_hi {i n : ℕ} (h : i < n) : (mask n).testBit (255+256*i) = true := by
  obtain ⟨j,hj⟩ := mask_split h
  have hm := mask_small i
  have hB := guard
  have hp : Gd*B^i = 2^(255+256*i) := by rw [pow_add,pow_mul];rfl
  have hq : B^(i+1) = 2^(256*(i+1)) := by rw [pow_mul];rfl
  have hu : mask i < B^i := by omega
  have hv : mask i < 2^(255+256*i) := by
    rw [←hp]
    exact hu.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have hw : Gd*B^i + mask i < 2^(256*(i+1)) := by
    rw [←hq,pow_succ]
    rw [←hp] at hv
    nlinarith only [hv,congrArg (· * B^i) hB.1]
  rw [hj,hq,Nat.testBit_two_pow_mul_add _ hw,if_pos (by omega)]
  rw [hp,← mul_one (2^(255+256*i)),Nat.testBit_two_pow_mul_add _ hv]
  simp
end Pack

end
end MAIS.O4.Dense
