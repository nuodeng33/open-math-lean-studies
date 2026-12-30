import KSFullTypeII
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace KSTorus
open MeasureTheory Filter Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def average (v : E) (f : C(E,ℝ)) : C(E,ℝ) where
  toFun x := ∫ t in (0:ℝ)..1, f (x + t • v)
  continuous_toFun := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact f.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))

theorem averageApply (v : E) (f : C(E,ℝ)) (x : E) :
    average v f x = ∫ t in (0:ℝ)..1, f (x+t • v) := rfl

def line (v : E) : C(E,ℝ) →ₗ[ℝ] C(E,ℝ) where
  toFun := average v
  map_add' := by
    intro f g
    ext x
    have c : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    exact intervalIntegral.integral_add ((f.continuous.comp c).intervalIntegrable _ _)
       ((g.continuous.comp c).intervalIntegrable _ _)
  map_smul' := by
    intro r f
    ext x
    exact intervalIntegral.integral_const_mul r (fun t : ℝ => f (x+t • v))

theorem lineApply (v : E) (f : C(E,ℝ)) (x : E) :
    line v f x = ∫ t in (0:ℝ)..1, f (x+t • v) := rfl

theorem lineConstant (v : E) (c : ℝ) :
    line v (ContinuousMap.const E c) = ContinuousMap.const E c := by
  ext x
  rw [lineApply]
  simp

theorem lineCommute (u v : E) (f : C(E,ℝ)) : line u (line v f) = line v (line u f) := by
  ext x
  let H := fun t s : ℝ => f (x+t • u+s • v)
  have hc : Continuous (Function.uncurry H) := by
    change Continuous (fun z : ℝ × ℝ => f (x+z.1 • u+z.2 • v))
    fun_prop
  have hi : IntegrableOn (Function.uncurry H)
      (uIoc (0:ℝ) 1 ×ˢ uIoc (0:ℝ) 1) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have e := intervalIntegral_intervalIntegral_swap hi
  simp only [lineApply]
  apply e.trans
  have k : H = (fun t s => f (x+s • v+t • u)) := by
    funext t s
    unfold H
    rw [add_right_comm]
  rw [k]

def box : List E → C(E,ℝ) →ₗ[ℝ] C(E,ℝ)
 | [] => LinearMap.id
 | v::l => (line v).comp (box l)

theorem boxConstant (l : List E) (c : ℝ) :
    box l (ContinuousMap.const E c) = ContinuousMap.const E c := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [box,LinearMap.comp_apply,ih,lineConstant]

theorem boxCommute (l : List E) (v : E) (f : C(E,ℝ)) :
    box l (line v f) = line v (box l f) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [box,LinearMap.comp_apply,LinearMap.comp_apply,ih,lineCommute]

theorem boxKill (l : List E) (v : E) (f : C(E,ℝ)) (h : v ∈ l)
    (z : line v f = 0) : box l f = 0 := by
  induction l with
  | nil => simp at h
  | cons u l ih =>
    rw [box,LinearMap.comp_apply]
    rcases List.mem_cons.mp h with rfl|k
    · rw [←boxCommute,z,map_zero]
    rw [ih k,map_zero]

end
end KSTorus
