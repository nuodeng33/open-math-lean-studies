module

public import StructureCompetition.SevenMarks.Path

/-!
# A moving square root rules out a rigid marking

SEVEN-MARK-BOUND-CHECK.md §2. A solution along a neighborhood
provides a kernel element whose position coordinate is one.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {y : Curve} {t : ℝ} {f : ℝ → Quad}

theorem Curve.variation (y : Curve) (t : ℝ) (i : Fin 6) :
    HasDerivAt (fun x => y.atRow x i) (y.velocity t i) t := by
  have h := hasDerivAt_id' t
  have d := ((h.mul_const (y.step i)).const_add (y.base i)).add
    ((h.pow 2).mul_const (Q y.axes y.W i))
  convert d using 1
  · funext x; simp [atRow,arcRows,panel]
  simp [velocity]

theorem Curve.variation_at (y : Curve) (t : ℝ) : DifferentiableAt ℝ y.atRow t := by
  unfold atRow arcRows
  fun_prop

theorem Curve.moving (h : PathAt f t)
    (he : ∀ᶠ x in 𝓝 t, y.atRow x = Q y.axes (f x)) :
    tangent y.axes (f t) (slope f t) = y.velocity t := by
  funext i
  exact ((h.square y.axes i).congr_of_eventuallyEq
    (f₁:=fun x => y.atRow x i) (he.mono fun _ hx => congrFun hx i)).unique (y.variation t i)

theorem Curve.not_rigid (h : PathAt f t)
    (he : ∀ᶠ x in 𝓝 t, y.atRow x = Q y.axes (f x)) :
    ¬ rigid y.axes (f t) (y.velocity t) := by
  intro hr
  exact one_ne_zero (hr 1 (slope f t) (by rw [one_smul,Curve.moving h he])).1

theorem Curve.positive_near (hp : 0 < y.atRow t 0) : ∀ᶠ x in 𝓝 t, 0 < y.atRow x 0 :=
  ((y.variation t 0).continuousAt.tendsto).eventually_const_lt hp

theorem Curve.nonzero_near {i : Fin 6} (hp : y.atRow t i ≠ 0) :
    ∀ᶠ x in 𝓝 t, y.atRow x i ≠ 0 :=
  (y.variation t i).continuousAt.eventually_ne hp

end
end StructureCompetition.SevenMarks
