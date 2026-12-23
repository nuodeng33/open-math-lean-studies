module

public import SharpLimits.Admission

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

variable {R S a f u x j v : ℕ} {p w : ℝ}

/-- In the initial fixed block the acceptance and collision losses
are both close to one. The arity doubles only on going backwards. -/
theorem Control.initial_block (h : Control R S a f u p w) (hj : 0 < j)
    (hx : a ≤ x) (fit : R^j*x ≤ S) (arity : 2^j*v ≤ u) :
    ∃ i c, Chain (4*S) f p w j i x v c ∧ i+3*x ≤ 4*S ∧
      1 ≤ c ∧ toll R^3*c ≤ (toll R^3)^(2^j) := by
  have rt := h.base
  have wide := h.wide
  have hp := toll_ge R
  have hn : 0 < toll R := zero_lt_one.trans_le hp
  induction j generalizing x v with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · rw [pow_one] at fit
      have le := (Nat.le_mul_of_pos_left x rt).trans fit
      have room := h.tiny (hx.trans le) fit h.nonneg h.initial
      refine ⟨x,toll R,.first (by omega) room,by omega,hp,?_⟩
      rw [pow_one,←pow_mul,←pow_succ]
      exact pow_le_pow_right₀ hp (by decide)
    have many := Nat.mul_le_mul_right x wide
    rw [pow_succ,mul_assoc] at fit arity
    obtain ⟨i,c,old,spent,paid,loss⟩ := ih pos (show a ≤ R*x by omega) fit arity
    have live : 0 < R*x := by have := h.pos; omega
    have room := h.tiny (b := 1/((R*x:ℕ):ℝ)) (show a ≤ R*x by omega) le_rfl
      (by positivity) (by rw [mul_one_div,div_self (by positivity : ((R*x:ℕ):ℝ) ≠ 0)])
    have uv : v ≤ u := by
      have le := Nat.le_mul_of_pos_left (2*v) (show 0 < 2^j by positivity)
      omega
    have cost := h.over (show a ≤ R*x by omega) uv
    have pay : toll R*c^2*overhead w v (R*x)^2 ≤ toll R^3*c^2 := by
      calc
        _ ≤ toll R*c^2*toll R^2 := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (zero_le_one.trans (overhead_ge ..)) cost _) (by positivity)
        _ = _ := by ring
    refine ⟨i+x,toll R^3*c^2,.next old live (by omega) room paid le_rfl pay,
      by omega,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) (one_le_pow₀ paid),?_⟩
    rw [pow_succ (2:ℕ) j,pow_mul]
    have hc := pow_le_pow_left₀
      (mul_nonneg (by positivity) (zero_le_one.trans paid)) loss 2
    convert hc using 1
    ring

end
end MultiplicationBudget.SharpLimits
