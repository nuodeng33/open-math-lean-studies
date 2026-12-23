module

public import StructureCompetition.SignedGluing.LocalPair

/-!
# Quadratic square rows as coordinates of a moving pencil

SIGNED-GLUING.md §3. The three leading parameters and eighteen
real entries are enough to test every affine position and the direction
at infinity. The numerical coordinates are the full six entries.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

abbrev Axes := ℝ × ℝ × ℝ
abbrev Panel := Axes × Six × Six × Six

def axes (P : Prefix) : Axes := (P.u,P.v,P.h)

def panel (P : Prefix) (a b : Coords) : Panel :=
  (axes P,rowsVector (readSquare P a),
    rowsVector ((productRows P (readQuad a.1) (readQuad b.1)).combine (readRows b.2.1) 2 (-4)),
    rowsVector (sqRows P (readQuad b.1)))

def readPanel (L : Retract) (x : TrialSpace) :=
  panel (pairBase x) (firstFrame L x) (secondFrame L x)

def arcRows (z : Panel) (t : ℝ) := z.2.1+t • z.2.2.1+t^2 • z.2.2.2
def reverseRows (z : Panel) (t : ℝ) := z.2.2.2+t • z.2.2.1+t^2 • z.2.1

def alongQuad (u v : Quad) (t : ℝ) :=
  (⟨u.a+t*v.a,u.b+t*v.b,u.c+t*v.c,u.d+t*v.d⟩ : Quad)

def mixedRows (P : Prefix) (u v : Quad) (m n : Rows) (t : ℝ) :=
  squareTest P (alongQuad u v t) (m.combine n 1 t)

theorem expand_rows (P : Prefix) (u v : Quad) (m n : Rows) (t : ℝ) :
    rowsVector (mixedRows P u v m n t) =
      rowsVector (squareTest P u m) + t • rowsVector ((productRows P u v).combine n 2 (-4)) +
      t^2 • rowsVector (sqRows P v) := by
  funext i
  fin_cases i <;> simp [rowsVector,mixedRows,squareTest,sqRows,productRows,polar,
    alongQuad,Rows.combine] <;> ring

theorem arc_rows (P : Prefix) (a b : Coords) (t : ℝ) :
    arcRows (panel P a b) t = rowsVector (mixedRows P (readQuad a.1) (readQuad b.1)
      (readRows a.2.1) (readRows b.2.1) t) :=
  (expand_rows P _ _ _ _ _).symm

theorem reverse_arc (z : Panel) {t : ℝ} (h : t ≠ 0) :
    reverseRows z t⁻¹ = (t⁻¹)^2 • arcRows z t := by
  funext i
  simp only [reverseRows,arcRows,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end
end StructureCompetition.SignedGluing
