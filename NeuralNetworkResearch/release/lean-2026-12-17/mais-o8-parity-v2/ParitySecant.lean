import ParityConverge
import Mathlib.Analysis.Calculus.DSlope

/-! Exact secant curvature of the physical full-batch recurrence. There
    is no division by a possibly dying gate or zero readout. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def decay (t : ℝ) := 1 / (1 + exp t)
def bend (t : ℝ) := - dslope decay 0 t

theorem bend_eq (t : ℝ) : t * bend t = 1 / 2 - decay t := by
  have h := sub_smul_dslope decay 0 t
  rw [sub_zero,smul_eq_mul,show decay 0 = 1/2 by norm_num [decay]] at h
  unfold bend
  rw [mul_neg,h,neg_sub]

theorem bend_zero : Tendsto bend (𝓝 0) (𝓝 (1/4)) := by
  have hd : HasDerivAt decay (-(1/4)) 0 := by
    have hh := (hasDerivAt_const (0:ℝ) (1:ℝ)).div
      ((Real.hasDerivAt_exp 0).const_add (1:ℝ)) (by norm_num)
    norm_num at hh ⊢
    exact hh
  have ht : Tendsto (dslope decay 0) (𝓝 0) (𝓝 (dslope decay 0 0)) :=
    continuousAt_dslope_same.mpr hd.differentiableAt
  rw [dslope_same,hd.deriv] at ht
  simpa only [bend,neg_neg] using ht.neg

def grad0 (S : State) := ∑ i : Site, xlinear S i

def curvature (η : ℝ) (S : State) := η * ∑ i : Site,
  weight eps i * max (g (u S) i) 0 ^ 2 * bend (label i * (a S * max (g (u S) i) 0))

def limitQ (η : ℝ) (U : Hidden) := η / 4 * ∑ i : Site, weight eps i * max (g U i) 0 ^ 2

theorem secant_item (S : State) (i : Site) :
    a S * (weight eps i * max (g (u S) i) 0 ^ 2 * bend (label i *
      (a S * max (g (u S) i) 0))) = xlinear S i - xread S i := by
  let m := max (g (u S) i) 0
  let t := label i * (a S * m)
  have ht : label i * f S (x i) = t := by rw [f,Fin.sum_univ_one];rfl
  have hs : label i ^ 2 = 1 := by rw [← sq_abs,abs_label,one_pow]
  calc
    _ = a S * (weight eps i * m ^ 2 * bend t) * label i ^ 2 := by rw [hs,mul_one]
    _ = weight eps i * label i * m * (t * bend t) := by unfold t; ring
    _ = _ := by
      rw [bend_eq,xlinear,xread,Mixed.residual,ht,decay]
      unfold m
      ring

theorem secant_step (η : ℝ) (S : State) :
    a (update L eps η S) = (1 - curvature η S) * a S + η * grad0 S := by
  have h : a S * curvature η S = η * (grad0 S - ∑ i : Site, xread S i) := by
    rw [curvature, mul_left_comm, Finset.mul_sum,grad0, ← Finset.sum_sub_distrib]
    exact congrArg (η * ·) (sum_congr rfl fun i _ => secant_item S i)
  rw [read_step]
  change a S + η * (∑ i : Site, xread S i) = _
  linarith

theorem curvature_limit {Y : ℕ → State} {U : Hidden} (η : ℝ)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    Tendsto (fun n => curvature η (Y n)) atTop (𝓝 (limitQ η U)) := by
  unfold curvature limitQ
  rw [show η / 4 * (∑ i : Site, weight eps i * max (g U i) 0 ^ 2) =
      η * ∑ i : Site, weight eps i * max (g U i) 0 ^ 2 * (1/4) by rw [← sum_mul];ring]
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro i _
  have hm := (g_limit hu i).max (tendsto_const_nhds (x:=(0:ℝ)))
  have ht := (ha.mul hm).const_mul (label i)
  rw [zero_mul,mul_zero] at ht
  exact ((hm.pow 2).const_mul _).mul (bend_zero.comp ht)

end MAIS.CoinLine.Parity
