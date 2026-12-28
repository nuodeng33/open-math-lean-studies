module

public import StructureCompetition.SignedGluing.Opposite

/-!
# Two opposite signed approximations to the individual tests

FIVE-JOINT.md §§3–4. A positive reciprocal parameter s gives a
finite actual input. Let the octic third row move by −ts and keep
the four cross coordinates and the old readout unchanged.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def oppositeSix (t s : ℝ) : Six := ![s,1+s,1-s,1,-1,t-s/2]
def oppositeData (t : ℝ) : Coords := (t • quadVector diagonal,0,0)
def oppositePoint (t s : ℝ) :=
  let P := examplePrefix (-t*s)
  packed (assembleSquare P (oppositeData t) (oppositeSix t s)) P.H

theorem opposite_real (t : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ q, oppositeSix t s = rowsVector (sqRows (examplePrefix (-t*s)) q) := by
  obtain ⟨q,hq⟩ := realize_chart (examplePrefix (-t*s)) 1 1 (-1) hs
  refine ⟨q,?_⟩
  rw [hq]
  funext i
  fin_cases i <;> simp [chartRows,residue_rows,oppositeSix,rowsVector,examplePrefix,
    Prefix.u,Prefix.v] <;> field_simp <;> ring

theorem opposite_signed {t s : ℝ} {σ : Bool} (ht : 0 ≤ orient σ (-t)) (hs : 0 < s) :
    oppositePoint t s ∈ signedImage σ := by
  let P := examplePrefix (-t*s)
  obtain ⟨q,hq⟩ := opposite_real t hs
  have he : overPrefix P (oppositePoint t s) := by
    unfold oppositePoint
    dsimp only
    rw [hq]
    exact ⟨_,P.H,assemble_mark P _ q,by simp,rfl⟩
  apply he.signed
  have hx : orient σ (-t*s) = orient σ (-t) * s := by cases σ <;> simp [orient]
  unfold P
  rw [example_eta,hx]
  exact mul_nonneg ht hs.le

theorem opposite_continuous (t : ℝ) : Continuous (oppositePoint t) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hp : SmoothPrefix s (fun x => examplePrefix (-t*x)) := by
    refine ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const,
      contDiffAt_const,?_,contDiffAt_const,contDiffAt_const⟩
    change ContDiffAt ℝ 1 (fun x : ℝ => 1/2 + -t*x) s
    fun_prop
  have hv : ContDiffAt ℝ 1 (oppositeSix t) s := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [oppositeSix] <;> fun_prop
  exact ((hp.assembly_smooth (v:=fun _ => oppositeData t) contDiffAt_const hv).prodMk
    hp.oct.vector).continuousAt

end
end StructureCompetition.SignedGluing
