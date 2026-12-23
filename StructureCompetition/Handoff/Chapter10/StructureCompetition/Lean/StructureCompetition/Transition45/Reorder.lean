module

public import StructureCompetition.Transition45.Simultaneous

/-! Different folds may require different choices of the 38 tangential equations. Return every branch to the common source. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : P} {a : X} {F : P × X → Y} {w : P → ℝ}
    {A : X ≃L[ℝ] Track × ℝ} {B : Y ≃L[ℝ] Track × ℝ}
    {s : Bool → P → Track × ℝ}

def reorder (A : X ≃L[ℝ] Track × ℝ) (B : Y ≃L[ℝ] Track × ℝ)
    (F : P × X → Y) (z : P × (Track × ℝ)) := B (F (z.1,A.symm z.2))

def back (A : X ≃L[ℝ] Track × ℝ) (s : Bool → P → Track × ℝ)
    (i : Bool) (q : P) := A.symm (s i q)

theorem Sheets.pull (h : Sheets (reorder A B F) p (A a) w s) :
    Sheets F p a w (back A s) := by
  refine ⟨h.wall_zero,h.analytic,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [back,h.through,A.symm_apply_apply]
  · exact fun i => A.symm.continuous.continuousAt.comp (h.cont i)
  · filter_upwards [h.exists_near] with q ok
    intro hq i
    exact B.injective ((ok hq i).trans (map_zero B).symm)
  · have ht : Tendsto (fun z : P × X => (z.1,A z.2)) (𝓝 (p,a)) (𝓝 (p,A a)) :=
      continuousAt_fst.prodMk (A.continuous.continuousAt.comp continuousAt_snd)
    filter_upwards [ht.eventually h.covers] with z cover
    intro root
    have eq : reorder A B F (z.1,A z.2) = 0 := by
      simp [reorder,root]
    obtain ⟨ok,i,hi⟩ := cover eq
    exact ⟨ok,i,(congrArg A.symm hi).trans (A.symm_apply_apply _)⟩
  · filter_upwards [h.split] with q hs
    intro hq
    obtain ⟨inj,an⟩ := hs hq
    exact ⟨fun _ _ e => inj (A.symm.injective e),
      fun i => (A.symm.toContinuousLinearMap.analyticAt _).comp (an i)⟩
  exact h.join.mono fun _ hz eq => congrArg A.symm (hz eq)

end
end StructureCompetition.Transition45
