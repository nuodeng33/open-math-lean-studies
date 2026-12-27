module

public import StructureCompetition.Transition45.FoldTest

/-! The cokernel kills the graph acceleration, leaving exactly the second directional derivative. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {p : P} {a : X} {t : ℝ} {F : P × (X × ℝ) → Y × ℝ}
    {v : P × ℝ → X} {s : Bool → P → ℝ} {w : P → ℝ}
variable {H : P × (X × ℝ) → ℝ}
variable {k : X} {L : Y →L[ℝ] ℝ}

theorem FoldTest.contact [CompleteSpace X]
    (h : FoldTest F p a t k L) (hv : AnalyticAt ℝ v (p,t))
    (hb : Branch (tangent F) 0 (p,t) a v) :
    Contact (scalar F v) p t := by
  have id : liftPoint v (p,t) = (p,a,t) := by simp [liftPoint,hb.start]
  have hs : AnalyticAt ℝ (measured F L) (liftPoint v (p,t)) := id.symm ▸ h.measure
  have hl : ∀ y : X × ℝ, fderiv ℝ (measured F L) (liftPoint v (p,t)) (0,y) = 0 := by
    rw [id]
    exact h.left
  have eq := reduction_eq (L := L) hb
  refine ⟨scalar_analytic h.analytic hv hb.start,?_,?_⟩
  · rw [vertical_eq eq,along_graph hv hs]
    exact hl _
  have hv' : vertical (scalar F v) =ᶠ[𝓝 (p,t)] vertical (measured F L ∘ liftPoint v) :=
    eq.eventuallyEq_nhds.mono fun _ h => vertical_eq h
  have hc := along_twice hv hs hl
  dsimp only at hc
  rw [vertical_eq hv',hc,id,velocity_kernel h.analytic h.minor h.kernel hv hb]
  exact h.cross

theorem FoldTest.classify [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]
    (h : FoldTest F p a t k L) :
    ∃ (v : P × ℝ → X) (c : P → ℝ) (d : ℝ) (u b : P × ℝ → ℝ),
      AnalyticAt ℝ v (p,t) ∧ Branch (tangent F) 0 (p,t) a v ∧
      Fold (scalar F v) p t c d u b ∧
      Sheets F p (a,t) (score (scalar F v) c d) (liftRoot v (root (score (scalar F v) c d) b)) := by
  obtain ⟨v,hv,hb⟩ := h.solve
  obtain ⟨c,d,u,b,ok⟩ := (h.contact hv hb).fold
  have he : scalar F v (p,t) = 0 := by
    simp [scalar,liftPoint,hb.start,h.zero]
  exact ⟨v,c,d,u,b,hv,hb,ok,(ok.sheets he).lift hv hb⟩

end
end StructureCompetition.Transition45
