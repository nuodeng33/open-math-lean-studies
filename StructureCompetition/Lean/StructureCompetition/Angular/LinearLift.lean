module

public import StructureCompetition.Angular.SlitFactors
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A real-analytic argument for each factor, changing by the signed half-turn on a half-period. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {a z : ℂ}

def relativeFactor (a : ℂ) (t : ℝ) := factor a (ray t)/factor (reference a) (ray t)

def linearPhase (a : ℂ) (t : ℝ) := basePhase a t+(relativeFactor a t).arg

theorem ray_analytic (t : ℝ) : AnalyticAt ℝ ray t :=
  analyticAt_cexp.restrictScalars.comp ((Complex.ofRealCLM.analyticAt t).fun_mul
    (analyticAt_const (v := Complex.I)))

theorem arg_analytic {f : ℝ → ℂ} {t : ℝ} (h : AnalyticAt ℝ f t) (hs : f t∈Complex.slitPlane) :
    AnalyticAt ℝ (fun s => (f s).arg) t := by
  simp only [←Complex.log_im]
  exact (Complex.imCLM.analyticAt _).comp ((analyticAt_clog hs).restrictScalars.comp h)

theorem factor_analytic (a : ℂ) (t : ℝ) :
    AnalyticAt ℝ (fun s => factor a (ray s)) t :=
  ((Complex.ofRealCLM.analyticAt _).comp ((Complex.imCLM.analyticAt _).comp
    (ray_analytic t))).fun_sub
    (((Complex.ofRealCLM.analyticAt _).comp ((Complex.reCLM.analyticAt _).comp
      (ray_analytic t))).fun_mul analyticAt_const)

theorem linear_analytic (ha : a.im≠0) (t : ℝ) : AnalyticAt ℝ (linearPhase a) t := by
  have hb : factor (reference a) (ray t)≠0 := by rw [reference_ray];exact ray_ne _
  have hh : AnalyticAt ℝ (relativeFactor a) t :=
    (factor_analytic a t).fun_div (factor_analytic _ _) hb
  exact (analyticAt_const.fun_mul (analyticAt_id.fun_sub analyticAt_const)).fun_add
    (arg_analytic hh (factor_slit (same_orientation ha) (ray_ne t)))

theorem linear_directed (a : ℂ) (t : ℝ) :
    directed (factor a (ray t)) (linearPhase a t) := by
  have hv : directed (relativeFactor a t) (relativeFactor a t).arg := (ray_arg _).symm
  have he := (directed_ray (basePhase a t)).mul hv
  rw [←reference_ray,relativeFactor,mul_div_cancel₀ _ (show factor (reference a) (ray t)≠0
    by rw [reference_ray];exact ray_ne _)] at he
  exact he

theorem relative_half (a : ℂ) (t : ℝ) : relativeFactor a (t+π)=relativeFactor a t := by
  have hn (b : ℂ) : factor b (-ray t)= -factor b (ray t) := by
    simp only [factor,Complex.neg_re,Complex.neg_im,Complex.ofReal_neg]
    ring
  rw [relativeFactor,ray_half,hn,hn,neg_div_neg_eq]
  rfl

theorem linear_half (a : ℂ) (t : ℝ) :
    linearPhase a (t+π)=linearPhase a t+(orientation a:ℝ)*π := by
  rw [linearPhase,linearPhase,relative_half,basePhase,basePhase]
  ring

end
end StructureCompetition.Angular
