module

public import StructureCompetition.SignedGluing.Recast

/-!
# Bounding the product of the two highest input entries

SIGNED-GLUING.md §2. An exact identity gives an unconditional
bound for aB without taking a limit or dividing by the first row.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure RowBound (K : ℝ) (R : Rows) : Prop where
  p : |R.p| ≤ K
  i : |R.i| ≤ K
  j : |R.j| ≤ K
  x : |R.x| ≤ K
  y : |R.y| ≤ K
  z : |R.z| ≤ K

def inputBound (K : ℝ) := √(2*K^3)

theorem input_identity (P : Prefix) (q : Quad) :
    P.h*(q.a*q.b)^2 = (sqRows P q).i*(sqRows P q).j/2-(sqRows P q).p*(sqRows P q).z := by
  simp only [sqRows,polar]
  ring

theorem bound_input {P : Prefix} {q : Quad} {K : ℝ} (hh : P.h ≠ 0)
    (hK : |P.h|⁻¹ ≤ K) (hQ : RowBound K (sqRows P q)) :
    |q.a*q.b| ≤ inputBound K := by
  have hk := (abs_nonneg _).trans hQ.p
  have hm (x y : ℝ) (hx : |x| ≤ K) (hy : |y| ≤ K) : |x*y| ≤ K^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) hk
  have hd : |P.h| * (q.a*q.b)^2 ≤ 2*K^2 := by
    rw [← abs_sq (q.a*q.b),← abs_mul,input_identity]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hm _ _ hQ.i hQ.j,hm _ _ hQ.p hQ.z,sq_nonneg K]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    _ = |P.h|⁻¹ * (|P.h| * (q.a*q.b)^2) := (inv_mul_cancel_left₀ (abs_ne_zero.mpr hh) _).symm
    _ ≤ K*(2*K^2) := mul_le_mul hK hd (by positivity) hk
    _ = _ := by ring

end
end StructureCompetition.SignedGluing
