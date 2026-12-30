module

public import LogRank.ChoiceTreeExample

/-! A fixed lookup alphabet at every level keeps the logarithmic rank overhead geometric with ratio two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

theorem charge (hr : r+1 ≤ 2^h) : 8*(r+1)^3 ≤ 2^(3+h*3) := by
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hr _)

theorem control (h : ℕ) :
    let f := ParityGrid.address h (2^131)
    8*((commMatrix f).rank+1)^3 ≤ 2^(408*2^h) ∧
      detCommComplexity f ≤ 133*3^h ∧ Mixed f (3*(4*3^h)+8) := by
  let f := ParityGrid.address h (2^131)
  have hp : 1 ≤ 2^h := Nat.one_le_pow _ _ (by decide)
  have hm : 1 ≤ 3^h := Nat.one_le_pow _ _ (by decide)
  have hu : (commMatrix f).rank ≤ 2^(134*2^h) := by
    rw [pow_mul]
    exact (ParityGrid.address_rank h (by positivity : 0 < 2^131)).trans
      (Nat.pow_le_pow_left (by norm_num) _)
  have hh : (commMatrix f).rank+1 ≤ 2^(134*2^h+1) := by
    have h₁ : 0 < 2^(134*2^h) := by positivity
    rw [pow_succ (2:ℕ) (134*2^h)]
    omega
  have hd := (ParityGrid.tree_protocol h (2^131)).cost_le
  rw [height,Nat.log_pow (by decide : 1 < 2)] at hd
  exact ⟨(charge hh).trans (Nat.pow_le_pow_right (by decide) (by omega)),hd,
    smaller (strong h) (by omega)⟩

theorem build (hs : 64 ≤ s) (h : ℕ) :
    Example s (4*s+408*2^h) (4*s+4+200*3^h) (2^(s-32)) (4*3^h) := by
  induction h with
  | zero => exact (seed hs).weaken (by omega) (by omega) (by omega)
  | succ h ih =>
    obtain ⟨hr,hd,hm⟩ := control h
    have ht : 1 ≤ 3^h := Nat.one_le_pow _ _ (by decide)
    have hb := ih.extend hm (by omega) hr hd
    rw [pow_succ (2:ℕ) h,pow_succ (3:ℕ) h]
    exact hb.weaken (by omega) (by omega) (by omega)

end LogRank.ChoiceTree
