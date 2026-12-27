module

public import StructureCompetition.Transition45.Covector

/-! The branch count and the first derivative of its wall follow from a single test on the unreduced equations. -/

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
variable {c : P → ℝ} {d : ℝ} {u b : P × ℝ → ℝ}

theorem FoldTest.normal_value (h : FoldTest F p a t k L) (q : P) :
    fderiv ℝ (measured F L) (p,a,t) (q,0) = normal L (fderiv ℝ F (p,a,t) (q,0)) := by
  have hd := ((normal L).hasFDerivAt.comp _ h.analytic.hasStrictFDerivAt.hasFDerivAt).fderiv
  rw [measured,hd]
  rfl

theorem FoldTest.signed_derivative (h : FoldTest F p a t k L)
    (hv : AnalyticAt ℝ v (p,t)) (hb : Branch (tangent F) 0 (p,t) a v)
    (hs : Fold (scalar F v) p t c d u b) (q : P) :
    fderiv ℝ (score (scalar F v) c d) p q = -d * normal L (fderiv ℝ F (p,a,t) (q,0)) := by
  have eq : score (scalar F v) c d = (-d) • level (scalar F v) c := by
    funext r
    simp [score,wall,smul_eq_mul]
  have hd := (hs.level.hasStrictFDerivAt.hasFDerivAt.const_smul (-d)).fderiv
  rw [eq,hd]
  change -d * fderiv ℝ (level (scalar F v) c) p q = _
  rw [h.level_derivative hv hb hs.center hs.critical.start,h.normal_value]

theorem FoldTest.sheets [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]
    (h : FoldTest F p a t k L) :
    ∃ (w : P → ℝ) (s : Bool → P → X × ℝ) (d : ℝ), Sheets F p (a,t) w s ∧
      d ≠ 0 ∧ ∀ q, fderiv ℝ w p q = d * normal L (fderiv ℝ F (p,a,t) (q,0)) := by
  obtain ⟨v,c,d,u,b,hv,hb,ok,hs⟩ := h.classify
  exact ⟨_,_,-d,hs,neg_ne_zero.mpr ok.nonzero,h.signed_derivative hv hb ok⟩

end
end StructureCompetition.Transition45
