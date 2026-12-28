module

public import StructureCompetition.SignedGluing.Invariant

/-!
# The affine and reversed divided differences

SIGNED-GLUING.md §3. Remove the artificial sixth-degree term at
infinity exactly. The divided differences extend across coincident
arguments and depend continuously on all twenty-one real entries.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def primaryAt (z : Panel) (t : ℝ) := testA z.1 (arcRows z t)
def secondaryAt (z : Panel) (t : ℝ) := testB z.1 (arcRows z t)

def slopeAt (z : Panel) (s t : ℝ) :=
  slopeA z.1 (arcRows z s) (arcRows z t) (z.2.2.1+(s+t) • z.2.2.2)

def backSlope (z : Panel) (t : ℝ) :=
  slopeA z.1 (reverseRows z t) z.2.2.2 (z.2.2.1+t • z.2.1)

theorem slope_identity (z : Panel) (s t : ℝ) :
    primaryAt z s-primaryAt z t = (s-t)*slopeAt z s t := by
  apply cubic_difference
  funext j
  simp only [arcRows,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem reverse_identity (z : Panel) (t : ℝ) :
    testA z.1 (reverseRows z t)-testA z.1 z.2.2.2 = t*backSlope z t := by
  apply cubic_difference
  funext j
  simp only [reverseRows,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem back_zero (z : Panel) : backSlope z 0 = infiniteTest z := by
  simp [backSlope,reverseRows,infiniteTest]

theorem HasSquare.back {z : Panel} {t : ℝ} (h : HasSquare z t) (ht : t ≠ 0)
    (ha : testA z.1 z.2.2.2 = 0) : backSlope z t⁻¹ = 0 := by
  have he := reverse_identity z t⁻¹
  rw [reverse_arc z ht,(cubic_scale ..).1,h.passes.1,ha,mul_zero,sub_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero ht)

theorem continuous_slope : Continuous (fun r : Panel × ℝ × ℝ =>
    slopeAt r.1 r.2.1 r.2.2) := by
  unfold slopeAt slopeA tri arcRows
  fun_prop

theorem continuous_back : Continuous (fun r : Panel × ℝ => backSlope r.1 r.2) := by
  unfold backSlope slopeA tri reverseRows
  fun_prop

end
end StructureCompetition.SignedGluing
