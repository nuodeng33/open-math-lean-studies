import FoldAcceleration

/-! A split map whose partial derivative is the projection onto
its first 38 coordinates, with unit second-order normal coefficient. -/
namespace MF25.RayJet
open StructureCompetition.Transition45 Filter Topology Set
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5600

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × Track × ℝ → Track × ℝ} {p : P} {a : Track × ℝ}

theorem split_minor (h : AnalyticAt ℝ F (p,a))
    (diag : ∀ u, fderiv ℝ F (p,a) (0,u) = (u.1,0)) :
    Regular (tangent F) ((p,a.2),a.1) := by
  have hi := hasFDerivAt_id (𝕜:=ℝ) ((p,a.2),a.1)
  have swap := hi.fst.fst.prodMk (hi.snd.prodMk hi.fst.snd)
  have d := (h.differentiableAt.hasFDerivAt.comp ((p,a.2),a.1) swap).fst
  refine ⟨ContinuousLinearEquiv.refl ℝ Track,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change v = fderiv ℝ (tangent F) ((p,a.2),a.1) (0,v)
  have aa : fderiv ℝ (tangent F) ((p,a.2),a.1) (0,v) =
      (fderiv ℝ F (p,a) (0,v,0)).1 :=
    congrArg (fun g : ((P × ℝ) × Track) →L[ℝ] Track => g (0,v)) d.fderiv
  rw [aa,diag]

theorem normal_zero (u : Track × ℝ) : normal (0 : Track →L[ℝ] ℝ) u = u.2 := sub_zero _

theorem split_test (h : AnalyticAt ℝ F (p,a)) (hz : F (p,a) = 0)
    (diag : ∀ u, fderiv ℝ F (p,a) (0,u) = (u.1,0))
    (cross : quad (measured F 0) (p,a) (direction P 0) = 1) :
    FoldTest F p a.1 a.2 0 0 := by
  refine ⟨h,hz,split_minor h diag,?_,?_,?_⟩
  · exact diag (0,1)
  · intro u
    have d := (normal (0 : Track →L[ℝ] ℝ)).hasFDerivAt.comp (p,a)
      h.differentiableAt.hasFDerivAt
    have e : fderiv ℝ (measured F 0) (p,a) (0,u) =
        normal (0 : Track →L[ℝ] ℝ) (fderiv ℝ F (p,a) (0,u)) :=
      congrArg (fun g : (P × Track × ℝ) →L[ℝ] ℝ => g (0,u)) d.fderiv
    exact e.trans ((normal_zero _).trans (congrArg Prod.snd (diag u)))
  intro e
  change fderiv ℝ (fderiv ℝ (measured F 0)) (p,a) (direction P 0) (direction P 0) = 0 at e
  rw [quad,e,smul_zero] at cross
  exact zero_ne_one cross

#print axioms split_minor
#print axioms split_test
end
end MF25.RayJet
