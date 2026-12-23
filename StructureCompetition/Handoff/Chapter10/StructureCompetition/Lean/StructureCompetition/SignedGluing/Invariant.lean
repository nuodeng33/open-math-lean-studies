module

public import StructureCompetition.SignedGluing.Admitted

/-!
# A factored invariant for genuine squares at a common prefix

SIGNED-GLUING.md §3. The identity h(aB)² = ij/2 − pz recovers the
reciprocal parameter without a separate input estimate. At both limiting
positions the two factors below vanish, but their denominators do not.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def denominator (x : Six) := x 1*x 2-2*x 0*x 5
def ratio (x : Six) := x 0/denominator x
def residual (a : Axes) (x : Six) := a.2.1*x 3+a.1*x 4-2*x 5
def factors (a : Axes) (x : Six) :=
  (ratio x,residual a x+2*a.2.2*ratio x*(x 3*x 4))

def invariant (p : ℝ × ℝ) := p.1*p.2

def value (z : Panel) (t : ℝ) := factors z.1 (arcRows z t)

theorem square_invariant (a : Axes) (q : Quad)
    (hd : denominator (rowsVector (polar a.1 a.2.1 a.2.2 q q)) ≠ 0) :
    a.2.2*invariant (factors a (rowsVector (polar a.1 a.2.1 a.2.2 q q))) =
      a.2.2-a.1*a.2.1/2 := by
  simp only [invariant,factors,ratio]
  field_simp
  simp [denominator,residual,rowsVector,polar]
  ring

theorem invariant_same {z : Panel} {s t : ℝ} (hs : HasSquare z s) (ht : HasSquare z t)
    (hh : z.1.2.2 ≠ 0) (ds : denominator (arcRows z s) ≠ 0)
    (dt : denominator (arcRows z t) ≠ 0) :
    invariant (value z s) = invariant (value z t) := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  rw [hu] at ds
  rw [hv] at dt
  rw [value,value,hu,hv]
  exact mul_left_cancel₀ hh ((square_invariant z.1 u ds).trans (square_invariant z.1 v dt).symm)

end
end StructureCompetition.SignedGluing
