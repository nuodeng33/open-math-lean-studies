module

public import StructureCompetition.SignedGluing.SmoothPrefix

/-!
# Smooth families of bounded polynomial expressions

FIVE-JOINT.md §2. The coefficient calculus also applies when the
coordinates, the base point and a perturbation vary independently.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SmoothRows (x : E) (f : E → ℝ[X]) :=
  ∀ n, ContDiffAt ℝ 1 (fun y => (f y).coeff n) x

variable {x : E} {f g : E → ℝ[X]} {a : E → ℝ}

theorem const_rows (x : E) (c : ℝ[X]) : SmoothRows x (fun _ => c) :=
  fun _ => contDiffAt_const

theorem SmoothRows.add (h : SmoothRows x f) (k : SmoothRows x g) :
    SmoothRows x (fun y => f y + g y) := by
  intro i
  simp only [coeff_add]
  exact (h i).add (k i)

theorem SmoothRows.mul (h : SmoothRows x f) (k : SmoothRows x g) :
    SmoothRows x (fun y => f y * g y) := by
  intro i
  simp only [coeff_mul]
  exact ContDiffAt.sum (fun j _ => (h j.1).mul (k j.2))

theorem SmoothRows.scale (h : SmoothRows x f) (ha : ContDiffAt ℝ 1 a x) :
    SmoothRows x (fun y => C (a y) * f y) := by
  intro i
  simp only [coeff_C_mul]
  exact ha.mul (h i)

theorem scalar_rows (h : ContDiffAt ℝ 1 a x) : SmoothRows x (fun y => C (a y)) := by
  simpa only [mul_one] using (const_rows x 1).scale h

theorem SmoothRows.square (h : SmoothRows x f) : SmoothRows x (fun y => f y ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem SmoothRows.vector (h : SmoothRows x f) :
    ContDiffAt ℝ 1 (fun y => coefficients (f y)) x := by
  have he : ContDiffAt ℝ 1 (fun y => fun i : Fin 65 => (f y).coeff i.val) x :=
    contDiffAt_pi.mpr (fun i => h i.val)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 65 => ℝ)).symm
  exact e.contDiff.contDiffAt.comp x he

variable {P : E → Prefix}

theorem SmoothPrefix.oct (h : SmoothPrefix x P) : SmoothRows x (fun y => (P y).H) := by
  have m (n : ℕ) := const_rows x (X^n)
  exact (m 8).add (((((((m 6).scale h.h6).add ((m 5).scale h.h5)).add
    ((m 4).scale h.h4)).add ((m 3).scale h.h3)).add ((m 2).scale h.h2)).add
      ((const_rows x X).scale h.h1))

theorem SmoothPrefix.low (h : SmoothPrefix x P) : SmoothRows x (fun y => (P y).L) :=
  (const_rows x (X^4)).add (((const_rows x (X^2)).scale h.d).add ((const_rows x X).scale h.e))

theorem SmoothPrefix.top (h : SmoothPrefix x P) : SmoothRows x (fun y => (P y).T) :=
  h.oct.mul h.low

end
end StructureCompetition.SignedGluing
