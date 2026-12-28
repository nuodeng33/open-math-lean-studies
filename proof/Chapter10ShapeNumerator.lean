module

public import Chapter10ShapePolynomial

/-! Jacobian of the translated and cleared shape map in the ordered
variables. Each row is read at exactly the same chart as the output. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

open RawPolynomial MvPolynomial Filter Topology

theorem shape_partial (x : Vec) (i : Fin 4) (j : Fin 39) :
    HasDerivAt (fun t : ℝ => shapeNum (unpack (x+t • Pi.single j (1:ℝ))) i)
      (shapeJac (unpack x) i j) 0 := by
  have he : (fun t : ℝ => shapeNum (unpack (x+t • Pi.single j (1:ℝ))) i) =
      (fun t : ℝ => eval₂ (Int.castRingHom ℝ) (Function.update
        (values (unpack x) (nil fiveTarget 0)) (colInput j)
        (values (unpack x) (nil fiveTarget 0) (colInput j)+t)) (shapePoly i)) := by
    funext t
    rw [← shape_real, basis_values]
  rw [he]
  exact eval_derivative ..

theorem shape_smooth_at {d : Ordered} (ha : ascending d) :
    DifferentiableAt ℝ shapeNum d := by
  have hs : DifferentiableAt ℝ (shape 0 ∘ Marks45.forget) d :=
    ((fixed_table shape shape_smooth 0).differentiable (by simp)).differentiableAt.comp d
      ((forget_smooth ha).differentiableAt (by simp))
  have hg : DifferentiableAt ℝ gapOrd d := by unfold gapOrd; fun_prop
  refine (hg.smul (hs.sub_const centralShape)).congr_of_eventuallyEq ?_
  filter_upwards [ascending_open.eventually_mem ha] with e he
  exact funext (shapeNum_eq he)

theorem shape_matrix {x : Vec} (ha : ascending (unpack x)) :
    LinearMap.toMatrix' (fderiv ℝ (shapeNum ∘ unpack) x).toLinearMap =
      (shapeJac (unpack x) : Matrix (Fin 4) (Fin 39) ℝ) := by
  have hc : DifferentiableAt ℝ (shapeNum ∘ unpack) x :=
    (shape_smooth_at ha).comp x coordinateEquiv.differentiableAt
  ext i j
  change ((fderiv ℝ (shapeNum ∘ unpack) x) (Pi.single j 1)) i = _
  have hl := ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single j (1:ℝ))).const_add x
  have hm : HasDerivAt (fun t : ℝ => x+t • Pi.single j (1:ℝ)) (Pi.single j 1) 0 := by
    simpa using hl
  have hc0 : HasFDerivAt (shapeNum ∘ unpack) (fderiv ℝ (shapeNum ∘ unpack) x)
      (x+(0:ℝ) • Pi.single j (1:ℝ)) := by simpa using hc.hasFDerivAt
  have hd := hc0.comp_hasDerivAt 0 hm
  have he := ((ContinuousLinearMap.proj (R := ℝ) i : Shape →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd)
  exact he.unique (shape_partial x i j)

#print axioms shape_matrix
end
end StructureCompetition.Physical45.Radial.FiveReduction
