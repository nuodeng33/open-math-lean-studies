module

public import RankCompetition.TR05.JetRobust

/-!
Polynomial families and their column maps on real coefficient spaces.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem analytic_scalar {f : Z → ℝ} (h : IsPoly f) (z : Z) : AnalyticAt ℝ f z := by
  induction h with
  | const => exact analyticAt_const
  | linear L => exact L.toContinuousLinearMap.analyticAt z
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem analytic_vector {ι : Type} [Fintype ι] {f : Z → ι → ℝ}
    (h : PMap f) (z : Z) : AnalyticAt ℝ f z :=
  (analyticAt_pi_iff (f := fun i z => f z i)).mpr fun i => analytic_scalar (h (LinearMap.proj i)) z

theorem derivative_scalar {f : Z → ℝ} (h : IsPoly f) (u : Z) :
    IsPoly (fun z => fderiv ℝ f z u) := by
  induction h with
  | const c =>
    simp only [fderiv_const_apply]
    exact IsPoly.const _
  | linear L =>
    let B := L.toContinuousLinearMap
    change IsPoly (fun z => fderiv ℝ (fun z => B z) z u)
    simp only [B.hasFDerivAt.fderiv]
    exact IsPoly.const _
  | @add f g hf hg i j =>
    have he : (fun z => fderiv ℝ (fun z => f z + g z) z u) =
        fun z => fderiv ℝ f z u + fderiv ℝ g z u := by
      funext z
      change fderiv ℝ (f+g) z u = _
      rw [((analytic_scalar hf z).differentiableAt.hasFDerivAt.add
        (analytic_scalar hg z).differentiableAt.hasFDerivAt).fderiv]
      rfl
    rw [he]
    exact i.add j
  | @mul f g hf hg i j =>
    have he : (fun z => fderiv ℝ (fun z => f z * g z) z u) =
        fun z => f z * fderiv ℝ g z u + g z * fderiv ℝ f z u := by
      funext z
      change fderiv ℝ (f*g) z u = _
      rw [((analytic_scalar hf z).differentiableAt.hasFDerivAt.mul
        (analytic_scalar hg z).differentiableAt.hasFDerivAt).fderiv]
      simp
    rw [he]
    exact (hf.mul j).add (hg.mul i)

theorem derivative_vector {ι : Type} [Fintype ι] {f : Z → ι → ℝ}
    (h : PMap f) (u : Z) : PMap (fun z => fderiv ℝ f z u) := by
  apply poly_pi
  intro i
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : (fun z => fderiv ℝ f z u i) = fun z => fderiv ℝ (L ∘ f) z u := by
    funext z
    rw [(L.hasFDerivAt.comp z (analytic_vector h z).differentiableAt.hasFDerivAt).fderiv]
    rfl
  rw [he]
  exact derivative_scalar (h L.toLinearMap) u

theorem line_value {ι : Type} [Fintype ι] {f : Z → ι → ℝ}
    (h : PMap f) (z u : Z) (i : ι) :
    HasDerivAt (fun s : ℝ => f (z+s • u) i) (fderiv ℝ f z u i) 0 := by
  have hr : HasDerivAt (fun s : ℝ => z + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have hf := (analytic_vector h z).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (by simp)
  exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt 0 hf

end RankCompetition.TR05.Jet
