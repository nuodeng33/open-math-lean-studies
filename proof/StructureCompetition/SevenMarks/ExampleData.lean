module

public import StructureCompetition.SevenMarks.Positions
public import StructureCompetition.SevenMarks.Endpoints

/-! SEVEN-MARK-MAX §2. Coefficients of the two rational pencils in the actual product chart. -/
@[expose] public section
namespace StructureCompetition.SevenMarks.Example
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def basePrefix : Prefix := ⟨2,2,6,6,-4,35/2,0,4⟩
def crossF : Quad := ⟨3,2,0,3⟩
def crossG : Quad := ⟨1,11/6,1,1⟩
def fixed (b : Bool) : Rows :=
  ⟨4/5,0,0,2*C₀ b 0,2*C₀ b 0,3*E₀ b 0/2⟩
def shift (b : Bool) := -22/9-2*change b*11285
def linear (b : Bool) : Rows :=
  ⟨4/5,4,4,shift b,shift b,-73/30 + 3*change b*251471/2⟩

/-- The paper uses (T,H,L,X²,X,1). The Lean chart uses coefficients 0,1,2,4,8,12. -/
def oldPart (a b c d e f : ℝ) : ℝ[X] :=
  C a*basePrefix.T + (C b*basePrefix.H + C c*basePrefix.L + C d*X^2 + C e*X) + C f

theorem oldPart_exact (a b c d e f : ℝ) :
    oldValue basePrefix (oldVector (oldPart a b c d e f)) = oldPart a b c d e f := by
  apply old_vector_eq
  have eq : oldPart a b c d e f =
      oldSlots basePrefix a b c (d+c*basePrefix.d) (e+c*basePrefix.e) f := by
    simp only [oldPart,oldSlots,fourSlots,Prefix.L,quartic,map_add,map_mul]
    ring
  rw [eq]
  exact oldSlots_mem basePrefix a b c (d+c*basePrefix.d) (e+c*basePrefix.e) f

def sample (b : Bool) : Data where
  P := basePrefix
  a := (quadVector crossF,rowsVector (fromSquare basePrefix crossF (fixed b)),oldVector (oldPart 1 (-1) 4 (-2) 0 (-2)))
  W := ![11/6,1,1]
  N := rowsVector ((productRows basePrefix crossF crossG).combine (linear b) (1/2) (-1/4))
  oldG := oldVector (oldPart (-3) 0 4 (-2) 0 (-3))
  oldY := oldVector (oldPart (-3) 1 3 4 (-3) 1)

theorem readouts (b : Bool) :
    oldValue basePrefix (sample b).a.2.2 = oldPart 1 (-1) 4 (-2) 0 (-2) ∧
    oldValue basePrefix (sample b).oldG = oldPart (-3) 0 4 (-2) 0 (-3) ∧
    oldValue basePrefix (sample b).oldY = oldPart (-3) 1 3 4 (-3) 1 :=
  ⟨oldPart_exact ..,oldPart_exact ..,oldPart_exact ..⟩

theorem h (b : Bool) : (sample b).P.h ≠ 0 := by
  norm_num [sample,basePrefix,Prefix.h,Prefix.u,Prefix.v]

theorem axes_eq (b : Bool) : (sample b).curve.axes = (2,2,3/2) := by
  norm_num [sample,Data.curve,axes,basePrefix,Prefix.h,Prefix.u,Prefix.v]

theorem base_eq (b : Bool) : (sample b).curve.base = rowsVector (fixed b) := by
  change rowsVector (squareTest basePrefix crossF (fromSquare basePrefix crossF (fixed b))) = _
  funext i
  fin_cases i <;> simp [squareTest,fromSquare,Rows.combine,rowsVector] <;> ring

theorem step_eq (b : Bool) : (sample b).curve.step = rowsVector (linear b) := by
  let s := productRows basePrefix crossF crossG
  change rowsVector (s.combine (s.combine (linear b) (1/2) (-1/4)) 2 (-4)) = _
  funext i
  fin_cases i <;> simp [Rows.combine,rowsVector] <;> ring

theorem row_eq (b : Bool) (x : ℝ) : (sample b).curve.atRow x =
    ![p x,2*A x,2*A x,2*C₀ b x,2*C₀ b x,3*E₀ b x/2] := by
  have w : (sample b).curve.W = crossG := rfl
  rw [Curve.atRow,Curve.panel,base_eq,step_eq,axes_eq,w,six_Q]
  funext i
  fin_cases i <;> simp [arcRows,rowsVector,fixed,linear,crossG,shift,C₀,E₀,p,A] <;> ring

theorem identity (b : Bool) (x : ℝ) :
    eval x (sample b).curve.rA = 4*R b x ∧ C₆ (sample b).curve.axes ((sample b).curve.atRow x) = 0 := by
  rw [((sample b).curve.tests x).1,axes_eq,row_eq]
  simp [Ra,C₆,left,right,D,R,Δ]
  ring

end
end StructureCompetition.SevenMarks.Example
