module

public import TiltDensity
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Tilt
open Trials Metric

def prim (v : ℝ≥0) (x : ℝ) : ℝ :=
  -(v:ℝ) * (1+x^2+2*v) * Real.exp (-x^2/(2*v))

theorem deriv (hv : 0 < (v:ℝ)) (x : ℝ) :
    HasDerivAt (prim v) (x * Real.exp (-x^2/(2*v)) * (1+x^2)) x := by
  have h := (hasDerivAt_id' x).pow 2
  have h' := (((h.const_add 1).add_const (2*(v:ℝ))).const_mul (-(v:ℝ))).mul
    ((h.neg.div_const (2*(v:ℝ))).exp)
  convert h' using 1
  · rfl
  · dsimp
    norm_num
    field_simp [hv.ne']
    <;> ring

theorem lim (hv : 0 < (v:ℝ)) : Tendsto (prim v) atTop (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x^2/(2*v)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by positivity)
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)
  have hz := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
  have ht := (he.const_mul (-(v:ℝ)*(1+2*v))).add (hz.const_mul (-(v:ℝ)*(2*v)))
  simp only [mul_zero,add_zero] at ht
  apply ht.congr
  intro x
  simp only [Function.comp_apply,prim,pow_one,neg_div]
  field_simp
  ring

def tail (x : ℝ) := (Ioi (1/((2 : ℕ) : ℝ):ℝ)).indicator (fun t => 1+t^2) x

theorem tail_integral (hv : 0 < (v:ℝ)) :
    (∫ z, tail ‖Ξ z‖ ∂iid 2 v) =
      (5/4+2*v) * Real.exp (-1/(8*v)) := by
  rw [density (f:=fun y => tail ‖y‖) (by exact_mod_cast hv.ne')]
  rw [MeasureTheory.integral_fun_norm_addHaar volume (fun t => pdf v t * tail t)]
  have hc : volume.real (ball (0:E) 1) = Real.pi := by
    simp [Measure.real_def,ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hc]
  have hr : Module.finrank ℝ E = 2 := by simp [E,Ambient]
  rw [hr]
  norm_num only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have h₁ : (fun x : ℝ => x * (pdf v x * tail x)) =
      (Ioi (1/2:ℝ)).indicator (fun x => (2*Real.pi*v)⁻¹ *
        (x * Real.exp (-x^2/(2*v)) * (1+x^2))) := by
    funext x
    by_cases h : 1/2 < x
    · unfold tail
      have h' : (1/((2 : ℕ) : ℝ):ℝ) < x := by simpa only [Nat.cast_ofNat] using h
      rw [indicator_of_mem (mem_Ioi.mpr h'),indicator_of_mem (mem_Ioi.mpr h),pdf]
      ring
    unfold tail
    have h' : x ∉ Ioi (1/((2 : ℕ) : ℝ):ℝ) := by simpa only [mem_Ioi, Nat.cast_ofNat] using h
    rw [indicator_of_notMem h',
      indicator_of_notMem (show x ∉ Ioi (1/2:ℝ) from h),mul_zero,mul_zero]
  have ht := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=1/2) (fun x _ => deriv hv x)
    (fun x hx => by have h : 0 < x := lt_trans (by norm_num) hx; positivity) (lim hv)
  rw [h₁,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1/2)),
    integral_const_mul,ht,prim]
  rw [show (-(1/2:ℝ)^2/(2*v)) = -1/(8*v) by ring]
  have hπ := Real.pi_pos
  field_simp
  ring

#print axioms tail_integral
end Tilt
end Dictionary
