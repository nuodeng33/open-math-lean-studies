module

public import SharpLimits.Initial

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

variable {R S a f u y j q v : ℕ} {p w : ℝ}

/-- For the remaining levels use exactly three quarters of the
previous width. All widths are integers without per-level rounding. -/
theorem Control.ordinary_block (h : Control R S a f u p w) (hj : 0 < j)
    (narrow : (toll R^3)^(2^j) ≤ 2)
    (hx : a ≤ 3^q*y) (fit : R^j*(4^q*y) ≤ S) (arity : 2^(j+q)*v ≤ u) :
    ∃ i c, Chain (4*S) f p w (j+q) i (3^q*y) v c ∧ i+3*(3^q*y) ≤ 4*S ∧
      1 ≤ c ∧ 32*c ≤ (64:ℝ)^(2^q) := by
  induction q generalizing y v with
  | zero =>
    simp only [pow_zero,one_mul,Nat.add_zero] at hx fit arity ⊢
    obtain ⟨i,c,hc,paid,one,loss⟩ := h.initial_block hj hx fit arity
    have small : c ≤ 2 := (le_mul_of_one_le_left (zero_le_one.trans one)
      (one_le_pow₀ (toll_ge _))).trans (loss.trans narrow)
    exact ⟨i,c,hc,paid,one,by linarith⟩
  | succ q ih =>
    let n := 3^q*y
    have head : 3^(q+1)*y = 3*n := by rw [pow_succ',mul_assoc]
    have prev : 3^q*(4*y) = 4*n := by unfold n;ring
    rw [head] at hx ⊢
    rw [pow_succ (4:ℕ) q,mul_assoc (4^q)] at fit
    rw [←Nat.add_assoc,pow_succ (2:ℕ) (j+q),mul_assoc] at arity
    obtain ⟨i,c,old,spent,one,bound⟩ := ih (y := 4*y) (v := 2*v)
      (by rw [prev];omega) fit arity
    rw [prev] at old spent
    have live : 0 < 4*n := by have := h.pos; omega
    have room := h.ordinary (show a ≤ 4*n by omega) (show 4*(3*n) ≤ 3*(4*n) by omega)
    have uv : v ≤ u := by
      have le := Nat.le_mul_of_pos_left (2*v) (show 0 < 2^(j+q) by positivity)
      omega
    have cost := (h.over (show a ≤ 4*n by omega) uv).trans (toll_le h.wide)
    have pay : 8*c^2*overhead w v (4*n)^2 ≤ 32*c^2 := by
      calc
        _ ≤ 8*c^2*2^2 := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (zero_le_one.trans (overhead_ge ..)) cost _) (by positivity)
        _ = _ := by ring
    rw [←Nat.add_assoc]
    refine ⟨i+3*n,32*c^2,.next old live (by omega) room one le_rfl pay,by omega,
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ one),?_⟩
    rw [pow_succ (2:ℕ) q,pow_mul]
    convert pow_le_pow_left₀ (by positivity) bound 2 using 1
    ring

end
end MultiplicationBudget.SharpLimits
