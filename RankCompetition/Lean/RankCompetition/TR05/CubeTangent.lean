module

public import RankCompetition.TR05.CubeProject
public import RankCompetition.TR05.MovingSpan
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Under the projection, a tangent is a tangent in its own layer
and a multiple of the simple vector in the opposite layer.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open Chart
variable (b : Bool)

theorem weight_line (a v : ℝ) :
    HasDerivAt (fun s : ℝ => weight b (a+s*v)) (sign b * v) 0 := by
  cases b
  · simpa [weight,sign] using (line a v).const_sub 1
  simpa [weight,sign] using line a v

theorem project_d (x v : Position (d+1)) :
    project b ((cube (d+1)).der x v) =
      (sign b * v 0) • (cube d).val (tail x) +
      weight b (x 0) • (cube d).der (tail x) (tail v) := by
  have h : HasDerivAt (fun s : ℝ => project b ((cube (d+1)).val (x+s • v)))
      (project b ((cube (d+1)).der x v)) 0 := by
    have hx : HasDerivAt (fun s : ℝ => (cube (d+1)).val (x+s • v))
        ((cube (d+1)).der x v) 0 :=
      hasDerivAt_pi.mpr fun i => (cube (d+1)).val_line x v i
    exact (project (d:=d) b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hx
  simp_rw [project_val] at h
  apply h.unique
  have ht : HasDerivAt (fun s : ℝ => (cube d).val (tail x + s • tail v))
      ((cube d).der (tail x) (tail v)) 0 :=
    hasDerivAt_pi.mpr fun i => (cube d).val_line (tail x) (tail v) i
  rw [add_comm ((sign b * v 0) • (cube d).val (tail x))]
  simpa only [zero_mul,add_zero,zero_smul] using!
    (weight_line b (x 0) (v 0)).smul ht

def short (w : Coeff (d+1)) : Coeff d :=
  (w.1 + sign b * w.2 0, tail w.2)

theorem project_tang (c : Bool) (x : Position d) (w : Coeff (d+1)) :
    project b (tang (cube (d+1)) (stack c x) w) =
      if b = c then tang (cube d) x (short b w)
      else (sign b * w.2 0) • (cube d).val x := by
  simp only [tang,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,project_val,project_d,
    stack_zero,stack_tail,weight_bit,short]
  by_cases h : b=c <;> simp [h,add_smul,add_assoc]

theorem short_zero {w : Coeff (d+1)} (h : short b w = 0)
    (hc : sign (!b) * w.2 0 = 0) : w = 0 := by
  have hw : w.2 0 = 0 := (mul_eq_zero.mp hc).resolve_left (by cases b <;> norm_num [sign])
  apply Prod.ext
  · simpa [short,hw] using congrArg Prod.fst h
  funext i
  cases i using Fin.cases with
  | zero => exact hw
  | succ i => exact congrFun (congrArg Prod.snd h) i

end RankCompetition.TR05.Binary
