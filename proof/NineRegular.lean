module
public import NineCheck
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Invertibility at each true real point follows from the derivative of the
contraction on the larger ball. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

open _root_.MultiplicationBudget.Nine.Dyadic
open Filter Topology

def joint (p : ℝ × Vec) := family p.1 p.2

lemma factor_analytic (z : ℝ × Vec) (l : List Ix) :
    AnalyticAt ℝ (fun p : ℝ × Vec => (l.map p.2).prod) z := by
  induction l with
  | nil => exact analyticAt_const
  | cons i t ih =>
    have a : AnalyticAt ℝ (fun p : ℝ × Vec => p.2 i) z :=
      ((ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).analyticAt z.2).comp analyticAt_snd
    exact a.mul ih

lemma row_analytic (z : ℝ × Vec) (l : List Term) :
    AnalyticAt ℝ (fun p : ℝ × Vec => (l.map (rowValue p.1 p.2)).sum) z := by
  induction l with
  | nil => exact analyticAt_const
  | cons a t ih =>
    have aa : AnalyticAt ℝ (fun p : ℝ × Vec => rowValue p.1 p.2 a) z :=
      (analyticAt_fst.pow _).mul (analyticAt_const.mul (factor_analytic _ _))
    exact aa.add ih

theorem joint_analytic (z : ℝ × Vec) : AnalyticAt ℝ joint z := by
  apply AnalyticAt.pi (f := fun i p => joint p i)
  intro i
  exact row_analytic z (groupRow wire i)

theorem initial_analytic (x : Vec) : AnalyticAt ℝ initial x := by
  rw [←family_zero]
  exact (joint_analytic (0,x)).comp (analyticAt_const.prod analyticAt_id)

variable {c : ZVec} {R : ZMat} {J : RI 31} {f : QBox}

theorem Checks.injective (a : Checks c R J f) {x : Vec} (hx : ‖x‖ ≤ realOf size) :
    Function.Injective (fderiv ℝ initial (unpack c + x)) := by
  let D := fderiv ℝ initial (unpack c + x)
  let T := (lin (linear R)).toContinuousLinearMap
  have dd : HasFDerivAt (action c) D x := by
    have dh : HasFDerivAt (fun y : Vec => unpack c + y) (ContinuousLinearMap.id ℝ Vec) x := by
      simpa using (hasFDerivAt_const (unpack c) x (𝕜 := ℝ)).add (hasFDerivAt_id (𝕜 := ℝ) x)
    exact (initial_analytic (unpack c + x)).differentiableAt.hasFDerivAt.comp x dh
  have df := (hasFDerivAt_id (𝕜 := ℝ) x).sub (T.hasFDerivAt.comp x dd)
  have lt : ‖x‖ < realOf (2*size) := by
    rw [size_twice]
    linarith [size_pos]
  have sm : ‖ContinuousLinearMap.id ℝ Vec - T.comp D‖ ≤ 1/2 := by
    apply df.le_of_lip' (by norm_num)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds lt)] with y hy
    exact a.lip (x:=y) (y:=x) (le_of_lt hy) (le_size hx)
  intro u v e
  have h := (ContinuousLinearMap.id ℝ Vec - T.comp D).le_of_opNorm_le sm (u-v)
  have hd : D (u-v) = 0 := by rw [map_sub,show D u = D v from e,sub_self]
  change ‖u-v - T (D (u-v))‖ ≤ (1/2:ℝ)*‖u-v‖ at h
  rw [hd,map_zero,sub_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))

theorem Checks.regular (a : Checks c R J f) {x : Vec} (hx : ‖x‖ ≤ realOf size) :
    (fderiv ℝ initial (unpack c + x)).IsInvertible := by
  let D := fderiv ℝ initial (unpack c + x)
  have hb : Function.Bijective D.toLinearMap :=
    ⟨a.injective hx,LinearMap.injective_iff_surjective.mp (a.injective hx)⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

#print axioms joint_analytic
#print axioms Checks.regular
end
end MultiplicationBudget.Nine
