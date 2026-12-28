module

public import TaperedConstruction.Mass

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

namespace Widths
variable (p : Widths)

theorem N_sum (s : ℕ) : p.N s = ∑ j ∈ Finset.range (s+1), p.w j := by
  induction s with
  | zero => rw [N,Finset.sum_range_one]
  | succ s ih => rw [N,ih,Finset.sum_range_succ _ (s+1)]

theorem N_bounds {s : ℕ} (h : p.w 0 ≤ 2 * p.w s) :
    p.N s ≤ (s+1) * p.w 0 ∧ (s+1) * p.w 0 ≤ 2 * p.N s := by
  have hc : ∑ _j ∈ Finset.range (s+1), p.w 0 = (s+1)*p.w 0 := by simp
  rw [N_sum,← hc,Finset.mul_sum]
  refine ⟨Finset.sum_le_sum (fun j _ => p.w_le j),Finset.sum_le_sum ?_⟩
  intro j hj
  exact h.trans (Nat.mul_le_mul_left _ (p.taper (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))

theorem W_bounds {s : ℕ} (h : p.w 0 ≤ 2 * p.w s) :
    p.w 0 * (s+1)^2 ≤ 2*(p.L s + p.N s) ∧
    p.L s + p.N s ≤ 2 * p.w 0 * (s+1)^2 := by
  induction s with
  | zero => rw [L,N];constructor <;> nlinarith
  | succ s ih =>
    obtain ⟨ha,hb⟩ := ih (h.trans (Nat.mul_le_mul_left _ (p.taper (Nat.le_succ _))))
    obtain ⟨hc,hd⟩ := p.N_bounds h
    have eq : p.L (s+1) + p.N (s+1) = p.L s + p.N s + 2*p.N (s+1) := by
      rw [L,N,step,e]
      ring
    rw [eq]
    constructor <;> nlinarith only [ha,hb,hc,hd,Nat.zero_le (p.w 0),Nat.zero_le (s*p.w 0)]

end Widths

namespace Rows

theorem length_bounds {p : Widths} {l : List Row} {s : ℕ} (h : ∀ t, p.w t = mass t l)
    (hs : ∀ u ∈ l, u.depth ≤ s) (hu : s*p.w 0 ≤ p.N s) :
    p.N s ^ 2 + p.w 0 * p.N s ≤ length p l + p.w 0 ^ 2 ∧
    length p l ≤ p.N s ^ 2 + p.w 0 * p.N s := by
  have upper : (∑ j ∈ Finset.range (s+1), (p.w j)^2) ≤ p.w 0 * p.N s := by
    rw [Widths.N_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [sq]; exact Nat.mul_le_mul_right _ (p.w_le j)
  have lower : 2*p.w 0 * p.N s ≤ (∑ j ∈ Finset.range (s+1), (p.w j)^2) + (s+1)*(p.w 0)^2 := by
    have hc : ∑ _j ∈ Finset.range (s+1), (p.w 0)^2 = (s+1)*(p.w 0)^2 := by simp
    rw [Widths.N_sum,Finset.mul_sum,←hc,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg ((p.w j:ℤ) - p.w 0)]
  rw [length_eq h hs]
  constructor
  · linarith only [lower,Nat.mul_le_mul_left (p.w 0) hu]
  · exact Nat.add_le_add_left upper _

end Rows
end
end MultiplicationBudget.TaperedConstruction
