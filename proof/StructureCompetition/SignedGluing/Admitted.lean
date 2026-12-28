module

public import StructureCompetition.SignedGluing.CubicRows

/-!
# A necessary condition for all moving pairs

SIGNED-GLUING.md §3. Keep both marked positions free. The pure
twenty case forces the coefficient of degree five in the first test to
vanish, even when the finite mark is unspecified.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def HasSquare (z : Panel) (t : ℝ) :=
  ∃ q, arcRows z t = rowsVector (polar z.1.1 z.1.2.1 z.1.2.2 q q)

def infiniteTest (z : Panel) := slopeA z.1 z.2.2.2 z.2.2.2 z.2.2.1

def Admitted (z : Panel) :=
  testA z.1 z.2.2.2 = 0 ∧
    ((∃ s t, s ≠ t ∧ HasSquare z s ∧ HasSquare z t) ∨ infiniteTest z = 0)

theorem slope_combine (a : Axes) (x : Six) (u v : Rows) (r s : ℝ) :
    slopeA a x x (rowsVector (u.combine v r s)) =
      r*slopeA a x x (rowsVector u)+s*slopeA a x x (rowsVector v) := by
  simp [slopeA,tri,rowsVector,Rows.combine]
  ring

theorem pure_infinite {P : Prefix} {a b : Coords} (hh : P.h ≠ 0)
    (h : LowMark P (frame P b)) : infiniteTest (panel P a b) = 0 := by
  obtain ⟨u,hu⟩ := pure_rows hh h
  simp only [infiniteTest,panel,hu,slope_combine,tangent_square]
  ring

theorem decoded.admitted {L : Retract} {x : TrialSpace} (h : decoded L x) :
    Admitted (readPanel L x) := by
  refine ⟨testA_square (pairBase x) (readQuad (secondFrame L x).1),?_⟩
  rcases h.2.2.2 with ⟨s,t,hn,_,hs,ht⟩|⟨_,hg⟩
  · exact Or.inl ⟨s,t,hn,h.mark hs,h.mark ht⟩
  rw [h.2.2.1] at hg
  exact Or.inr (pure_infinite h.1 hg)

theorem HasSquare.passes {z : Panel} {t : ℝ} (h : HasSquare z t) :
    testA z.1 (arcRows z t) = 0 ∧ testB z.1 (arcRows z t) = 0 := by
  obtain ⟨q,hq⟩ := h
  let P : Prefix := ⟨0,0,z.1.1,z.1.2.1,0,z.1.2.2,0,0⟩
  have ha : axes P = z.1 := by simp [P,axes,Prefix.h,Prefix.u,Prefix.v]
  have hx : sqRows P q = polar z.1.1 z.1.2.1 z.1.2.2 q q := by
    simp [sqRows,P,Prefix.h,Prefix.u,Prefix.v]
  rw [hq,← hx,← ha]
  exact ⟨testA_square _ _,testB_square _ _⟩

end
end StructureCompetition.SignedGluing
