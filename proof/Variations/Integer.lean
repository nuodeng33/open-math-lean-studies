module

public import Variations.Count

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open ReverseBounds AlgebraicBoundary

variable {K : Type} [Field K] [CharZero K] {b r m n s t : ℕ}
  {P : Route K} {p : K[X]}

def factor (s t : ℕ) := 1+s+18*t

lemma factor_pos (s t : ℕ) : 1 ≤ factor s t := by unfold factor; omega

lemma Route.Valid.quadratic (h : P.Valid b n) (hit : p ∈ P.V n) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i.val))
    (init : 2*r < 2^s) (stop : n < rise t) :
    n^2 ≤ (16*(totalCost n-r)+4*n)*factor s t := by
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · simp
  let e := totalCost n-r
  let N := 4*e/n+1
  have pn : 0 < N := Nat.succ_pos _
  have le : n*N ≤ 4*e+n := by
    unfold N
    rw [mul_comm,Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have pay : 4*e ≤ n*N := by
    exact (Nat.lt_mul_div_succ (4*e) pos).le
  have hc : n < 4*N*factor s t := by
    rcases le_or_gt N n with small|large
    · exact h.count hit hd hi pn pay init (small.trans_lt stop)
    exact large.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      (Nat.le_mul_of_pos_right _ (factor_pos s t)))
  have lower := Nat.mul_le_mul_left n hc.le
  have upper := Nat.mul_le_mul_right (factor s t) le
  change n^2 ≤ (16*e+4*n)*factor s t
  nlinarith only [lower,upper]

lemma increase (hn : n ≤ m) (hr : r ≤ totalCost n) :
    16*(totalCost n-r)+4*n+(m^2-n^2) ≤ 16*(totalCost m-r)+4*m := by
  have h₂ := Nat.pow_le_pow_left hn 2
  unfold totalCost at hr ⊢
  omega

theorem finite_bound (h : IndependentPoint b m r) (init : 2*r < 2^s)
    (stop : m < rise t) :
    m^2 ≤ (16*(totalCost m-r)+4*m)*factor s t := by
  obtain ⟨K,_,_,p,n,V,hn,hist,hp,hd,hi⟩ := h.history
  obtain ⟨P,hP,rfl⟩ := Route.exists_route hist
  have hr := history_short hist hp hi
  have hx := hP.quadratic hp hd hi init (hn.trans_lt stop)
  have inc := Nat.mul_le_mul_right (factor s t) (increase hn hr (m := m))
  rw [Nat.add_mul] at inc
  have le := Nat.le_mul_of_pos_right (m^2-n^2) (factor_pos s t)
  have := Nat.pow_le_pow_left hn 2
  omega

end
end MultiplicationBudget.Variations
