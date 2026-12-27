module

public import LogRank.SignalScore

/-! A finite public label can steer the inputs to different product
laws. Only its information under the uniform product input matters,
even if the set of labels is enormous. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive

structure Scheme (X Y I : Type) [Fintype X] [Fintype Y] [Fintype I] (t : ℕ) where
  prob : I → ℝ
  left : I → X → ℝ
  right : I → Y → ℝ
  accept : I → Bool → X → Y → ℝ
  pos : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  prior : ∀ x y, (∑ i, prob i * (left i x * right i y)) = 1
  rows : ∀ i, Law (left i)
  cols : ∀ i, Law (right i)
  bounded : ∀ i b x y, accept i b x y ∈ Set.Icc (0:ℝ) 1
  cost : ∀ i b, Cost (accept i b) ((2:ℝ)^t)

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {f : X → Y → Bool}
    {b : Bool} {K p t : ℕ} {e : ℝ}

namespace Scheme

def information (M : Scheme X Y I t) :=
  ∑ i, M.prob i * (div (M.left i) + div (M.right i))

def action (M : Scheme X Y I t) (b : Bool) :=
  ∑ i, M.prob i • (pair (M.left i) (M.right i) * M.accept i b)

theorem reward_sum (M : Scheme X Y I t) (b : Bool) (W : X → Y → ℝ) :
    mass (M.action b * W) =
      ∑ i, M.prob i * mass (pair (M.left i) (M.right i) * M.accept i b * W) := by
  rw [action,sum_mul,mass,box_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mass,box,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem upper [Nonempty X] [Nonempty Y] (M : Scheme X Y I t)
    (h : Correlation.Calibrated f b K p e) (ha : threshold t ≤ Correlation.exponent K p) :
    64*t*mass (M.action b*reward f b e) ≤
      (3*t+384*(M.information+2))*e*area X Y := by
  have hh i := mul_le_mul_of_nonneg_left
    (single h ha (M.rows i) (M.cols i) (M.bounded i b) (M.cost i b)) (M.pos i)
  have he := sum_le_sum (s := univ) fun i _ => hh i
  rw [reward_sum]
  apply le_trans _ (he.trans _)
  · rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  apply le_of_eq
  calc
    _ = ∑ i, ((3*t+384*2)*M.prob i +
        384*(M.prob i*(div (M.left i)+div (M.right i))))*e*area X Y := by
          apply sum_congr rfl
          intro i _
          ring
    _ = _ := by rw [← sum_mul,← sum_mul,sum_add_distrib,← mul_sum,M.total,
        ← mul_sum,information]; ring

end Scheme

end LogRank.Signal
