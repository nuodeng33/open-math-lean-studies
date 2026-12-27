module

public import LogRank.GibbsSignal

/-! Exact marginal optimality identities. Subtracting them from
global optimality removes every constant loss in the mixed estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive

variable {X Y : Type} [Fintype X] [Fintype Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}

def field (W : X → Y → ℝ) (q : Y → ℝ) (x : X) :=
  avg (fun y => q y*W x y)

theorem value_row (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    value W p q = priceAt (field W q) p - 4*div q := by
  have he : expectation W p q = avg (fun i => p i*field W q i) := by
    unfold expectation field avg mass box pair area
    simp only [Pi.mul_apply,mul_assoc,← mul_sum,← mul_div_assoc,← sum_div]
    simp only [div_eq_mul_inv,mul_inv,mul_comm,mul_assoc]
  rw [value,he,priceAt]
  ring

theorem value_swap (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    value (Function.swap W) q p = value W p q := by
  unfold value expectation mass box area
  rw [sum_comm,mul_comm (Fintype.card Y:ℝ),add_comm (div q)]
  simp only [pair,Pi.mul_apply,Function.swap,mul_comm]

theorem Opt.swap (h : Opt W p q) : Opt (Function.swap W) q p := by
  refine ⟨h.right,h.left,fun u v hu hv => ?_⟩
  rw [value_swap W v u,value_swap W p q]
  exact h.best _ _ hv hu

theorem Opt.left_gibbs [Nonempty X] (h : Opt W p q) : p = gibbs (field W q) := by
  apply gibbs_unique _ h.left
  intro u hu
  have hh := h.best _ _ hu h.right
  rw [value_row,value_row] at hh
  linarith only [hh]

theorem Opt.line [Nonempty X] (h : Opt W p q) (hu : Law u) :
    value W u q = value W p q - 4*relative u p := by
  have hh := h.left_gibbs
  rw [value_row,value_row,priceAt_eq _ hu,priceAt_eq _ h.left,← hh,relative_self]
  ring

theorem Opt.mixed [Nonempty X] [Nonempty Y] (h : Opt W p q) (hu : Law u) (hv : Law v) :
    expectation W (u-p) (v-q) ≤ 4*(relative u p+relative v q) := by
  have hl := h.line hu
  have hr := h.swap.line hv
  rw [value_swap W p v,value_swap W p q] at hr
  have he : expectation W (u-p) (v-q) =
      value W u v - value W u q - value W p v + value W p q := by
    unfold value expectation mass box pair
    simp only [Pi.mul_apply,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib,sub_div]
    ring
  rw [he]
  linarith only [h.best _ _ hu hv,hl,hr]

end LogRank.Signal
