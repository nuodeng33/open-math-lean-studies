module

public import LogRank.GeometricCharges

/-!
An unconditional root-rank times logarithm estimate, by finite
sign tests and orthogonal projections. This order of growth
is known. It is not the polylogarithmic conjecture.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.OrthogonalBound

open LogRankConjecture
variable {X Y : Type} [Fintype X] [Fintype Y]

def level (r : ℕ) := (height r+1)/2

theorem scale (r : ℕ) : r ≤ 4^level r+1 ∧ level r ≤ height r ∧
    2^level r ≤ 2*(Nat.sqrt r+1) := by
  have h₁ : height r ≤ 2*level r := by unfold level; omega
  have h₂ : 2*level r ≤ height r+1 := by unfold level; omega
  refine ⟨?_,by omega,?_⟩
  · have h := (lt_two_height r).trans_le (Nat.pow_le_pow_right (by decide) h₁)
    rw [pow_mul] at h
    exact (show r ≤ 4^level r from h.le).trans (Nat.le_succ _)
  by_cases hr : r=0
  · subst r
    decide
  have hu : 2^(2*level r) ≤ 4*r := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) h₂).trans
    unfold height
    rw [pow_succ',pow_succ']
    have := Nat.pow_log_le_self 2 hr
    omega
  rw [Nat.mul_comm 2,pow_mul] at hu
  by_contra! hx
  have ht := Nat.pow_le_pow_left hx.le 2
  have hs := Nat.lt_succ_sqrt' r
  nlinarith only [ht,hu,hs]

theorem protocol (f : X → Y → Bool) : Computes f (work (level (bitMatrix f).rank)) :=
  levels _ X Y f (scale _).1

theorem root_rank (f : X → Y → Bool) :
    let r := (commMatrix f).rank
    detCommComplexity f ≤ 8192*(Nat.sqrt r+1)*(height r+1) := by
  let r := (bitMatrix f).rank
  apply (protocol f).cost_le.trans
  obtain ⟨_,hl,hb⟩ := scale r
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 4096 (Nat.add_le_add_right hl 1)) hb).trans_eq
    (show 4096*(height r+1)*(2*(Nat.sqrt r+1))=8192*(Nat.sqrt r+1)*(height r+1) by ring)

end LogRank.OrthogonalBound
