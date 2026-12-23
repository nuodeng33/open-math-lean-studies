module

public import StructureCompetition.PencilSelection.CheckedChart

/-!
# The parallel direction passes both strict tests

PENCIL-SELECTION.md §1 and PARALLEL-REPAIR.md §3. The two-column
determinant and the slope difference stay away from zero on the
entire normalized box. No branch selection enters these tests.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def CheckedChart.eta (D : CheckedChart) :=
  (D.i*(D.linear.j/2)+D.j*(D.linear.i/2))-D.i*D.j*D.linear.p-D.linear.z/2

def CheckedChart.parallelDet (D : CheckedChart) :=
  D.linear.i/2*D.j-D.linear.j/2*D.i

def CheckedChart.lam (D : CheckedChart) (P : CheckedPrefix) :=
  let a := D.linear.x/2+D.eta*(P.u/P.h)
  let b := D.linear.y/2+D.eta*(P.v/P.h)
  (a*D.j-b*D.i)/D.parallelDet

def CheckedChart.discriminant (D : CheckedChart) := D.linear.p.sq-4*D.base.p

theorem CheckedChart.eta_val (D : CheckedChart) : D.eta.val = D.val.eta := rfl

theorem CheckedChart.lam_val (D : CheckedChart) (P : CheckedPrefix) :
    (D.lam P).val = D.val.lam P.val := rfl

def infinityTests (z : InBox) : Bool :=
  let D := checkedChart z
  let P := checkedPrefix z
  D.parallelDet.nonzero && (D.lam P-D.r).nonzero &&
    (D.discriminant*1000-16).positive && (17-D.discriminant*1000).positive

theorem infinity_checked (z : InBox) : infinityTests z = true := by
  change infinityTests midSeed = true
  decide +kernel

theorem seed_infinity (z : InBox) : GoodInfinity (seedChart z.val) (seedPrefix z.val) := by
  have h := infinity_checked z
  simp only [infinityTests,Bool.and_eq_true] at h
  exact ⟨CheckedScalar.ne h.1.1.1,sub_ne_zero.mp (CheckedScalar.ne h.1.1.2)⟩

theorem seed_discriminant (z : InBox) :
    let D := seedChart z.val
    16/1000 < D.linear.p^2-4*D.base.p ∧ D.linear.p^2-4*D.base.p < 17/1000 := by
  have h := infinity_checked z
  simp only [infinityTests,Bool.and_eq_true] at h
  have h₁ : 0 < (checkedChart z).discriminant.val*1000-16 := CheckedScalar.pos h.1.2
  have h₂ : 0 < 17-(checkedChart z).discriminant.val*1000 := CheckedScalar.pos h.2
  change 16/1000 < (checkedChart z).discriminant.val ∧
      (checkedChart z).discriminant.val < 17/1000
  constructor <;> linarith only [h₁,h₂]

end
end StructureCompetition.PencilSelection
