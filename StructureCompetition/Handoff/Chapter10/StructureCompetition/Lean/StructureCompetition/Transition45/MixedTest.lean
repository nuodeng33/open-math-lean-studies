module

public import StructureCompetition.Transition45.Reorder

/-! Encode the three rank-38 tests in arbitrary source and target bases and retain the original parameter normals. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : P} {a : X} {F : P × X → Y} {w : P → ℝ}
    {A : X ≃L[ℝ] Track × ℝ} {B : Y ≃L[ℝ] Track × ℝ}
    {s : Bool → P → Track × ℝ}

def MixedTest (F : P × X → Y) (p : P) (a : X) (N : P → ℝ) : Prop :=
  ∃ (A : X ≃L[ℝ] Track × ℝ) (B : Y ≃L[ℝ] Track × ℝ)
    (k : Track) (L : Track →L[ℝ] ℝ),
    FoldTest (reorder A B F) p (A a).1 (A a).2 k L ∧
      ∀ q, normal L (fderiv ℝ (reorder A B F) (p,A a) (q,0)) = N q

theorem MixedTest.branches [CompleteSpace P] {N : P → ℝ} (h : MixedTest F p a N) :
    ∃ (w : P → ℝ) (b : Bool → P → X) (d : ℝ), Sheets F p a w b ∧
      d ≠ 0 ∧ ∀ q, fderiv ℝ w p q = d * N q := by
  obtain ⟨A,B,k,L,hk,row⟩ := h
  obtain ⟨w,b,d,hs,ne,eq⟩ := hk.sheets
  refine ⟨w,back A b,d,Sheets.pull (A := A) (B := B) hs,ne,?_⟩
  exact fun q => (eq q).trans (congrArg (d * ·) (row q))

end
end StructureCompetition.Transition45
