module

public import StructureCompetition.SignedGluing.SmoothRows

/-!
# Dependence of the six old columns

FIVE-JOINT.md §2. Both reduced columns and the restored old
readout vary smoothly even through zero residue.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {P : E → Prefix}

theorem SmoothPrefix.reduced_octic (h : SmoothPrefix x P) :
    SmoothRows x (fun y => (P y).table.octic) := by
  have m (n : ℕ) := const_rows x (X^n)
  exact (((m 8).add ((m 6).scale h.h6)).add ((m 5).scale h.h5)).add ((m 3).scale h.h3)

theorem SmoothPrefix.reduced_twelve (h : SmoothPrefix x P) :
    SmoothRows x (fun y => (P y).table.twelve) := by
  have m (n : ℕ) := const_rows x (X^n)
  have r := h.h4.add (h.h6.mul h.d)
  have h₁ := h.h6.add h.d
  have h₂ := h.h5.add h.e
  have h₃ := (h.h3.add (h.h6.mul h.e)).add (h.h5.mul h.d)
  have h₄ := ((h.h2.add (h.h4.mul h.d)).add (h.h5.mul h.e)).sub (r.mul h.h6)
  have h₅ := ((h.h1.add (h.h3.mul h.d)).add (h.h4.mul h.e)).sub (r.mul h.h5)
  have h₆ := ((h.h1.mul h.d).add (h.h2.mul h.e)).sub (r.mul h.h3)
  exact ((((((m 12).add ((m 10).scale h₁)).add ((m 9).scale h₂)).add
    ((m 7).scale h₃)).add ((m 6).scale h₄)).add ((m 5).scale h₅)).add ((m 3).scale h₆)

theorem SmoothPrefix.old (h : SmoothPrefix x P) {v : E → Six} (hv : ContDiffAt ℝ 1 v x) :
    SmoothRows x (fun y => oldValue (P y) (v y)) := by
  have q := contDiffAt_pi.mp hv
  have m (n : ℕ) := const_rows x (X^n)
  exact ((((((m 4).scale (q 3)).add ((m 2).scale (q 2))).add
    ((const_rows x X).scale (q 1))).add (scalar_rows (q 0))).add
      (h.reduced_octic.scale (q 4))).add (h.reduced_twelve.scale (q 5))

theorem SmoothPrefix.operand (h : SmoothPrefix x P) {v : E → Four} (hv : ContDiffAt ℝ 1 v x) :
    SmoothRows x (fun y => (P y).operand (readQuad (v y))) := by
  have q := contDiffAt_pi.mp hv
  exact (((h.oct.scale (q 0)).add (h.low.scale (q 1))).add
    ((const_rows x (X^2)).scale (q 2))).add ((const_rows x X).scale (q 3))

theorem SmoothPrefix.rows (h : SmoothPrefix x P) {v : E → Six} (hv : ContDiffAt ℝ 1 v x) :
    SmoothRows x (fun y => (P y).rows (readRows (v y))) := by
  have q := contDiffAt_pi.mp hv
  have u := const_rows x (X^2)
  have v := const_rows x X
  have j := const_rows x (X^3)
  have low := (((h.low.mul u).scale (q 3)).add ((h.low.mul v).scale (q 4))).add (j.scale (q 5))
  exact (((h.oct.square.scale (q 0)).add ((h.oct.mul u).scale (q 1))).add
    ((h.oct.mul v).scale (q 2))).add low

end
end StructureCompetition.SignedGluing
