module

public import StructureCompetition.Transition45.Signed

/-! For target displacements, the derivative of the wall is the cokernel covector up to a nonzero scalar. -/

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
variable {y : Y × ℝ}

theorem target_change (ha : AnalyticAt ℝ F (p,a,t)) (y q : Y × ℝ) :
    fderiv ℝ (residual F) ((p,y),a,t) ((0,q),0) = -q := by
  let G := fun z : (P × (Y × ℝ)) × (X × ℝ) => (z.1.1,z.2)
  let dG := ((ContinuousLinearMap.fst ℝ P (Y × ℝ)).comp
    (.fst ℝ (P × (Y × ℝ)) (X × ℝ))).prod (.snd ℝ (P × (Y × ℝ)) (X × ℝ))
  have hg : HasFDerivAt G dG ((p,y),a,t) := hasFDerivAt_fst.fst.prodMk hasFDerivAt_snd
  have hF : HasFDerivAt F (fderiv ℝ F (p,a,t)) (G ((p,y),a,t)) :=
    ha.hasStrictFDerivAt.hasFDerivAt
  have eq := ((hF.comp _ hg).sub hasFDerivAt_fst.snd).fderiv
  change fderiv ℝ ((F ∘ G)-(fun z => z.1.2)) _ _ = _
  rw [eq]
  change fderiv ℝ F (p,a,t) (0,0) - q = _
  rw [show ((0,0) : P × X × ℝ) = 0 from rfl,map_zero,zero_sub]

theorem target_sheets [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]
    (ha : AnalyticAt ℝ F (p,a,t)) (h : FoldTest (residual F) (p,y) a t k L) :
    ∃ w s d, Sheets (residual F) (p,y) (a,t) w s ∧
      (d : ℝ) ≠ 0 ∧ ∀ q : Y × ℝ, fderiv ℝ w (p,y) (0,q) = d * normal L q := by
  obtain ⟨w,s,d,hs,ne,eq⟩ := h.sheets
  refine ⟨w,s,-d,hs,neg_ne_zero.mpr ne,?_⟩
  intro q
  rw [eq,target_change ha,map_neg,mul_neg,neg_mul]

end
end StructureCompetition.Transition45
