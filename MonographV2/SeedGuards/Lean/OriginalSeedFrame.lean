import BothSeed
import StructureCompetition.PencilSelection.RootChecks

/-! Section 10.8.1. The original closed box and the contraction box have
different centers. Enclose every original input by enlarging each integer
radius by 2^25 units of size 2^(-224). -/
namespace Ch10Closure.OriginalPencil
open Ch10Closure.OneDirection StructureCompetition.PencilSelection
noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

abbrev Printed := {z : SeedVector // OriginalBox (listSeed z)}

def reference : Printed := by
  refine ⟨seedCenter,by simp [listSeed],?_⟩
  intro i hi
  rw [listSeed_get _ _ hi]
  exact (center_comparison ⟨i,hi⟩).le.trans (by norm_num)

theorem printed_slot (z : Printed) (i : ℕ) :
    |slot i z.val - jetScalar (jetSeed[i]?.getD 0)| ≤
      ((2^124 + 2^25 : ℕ) : ℝ) / jetUnit := by
  rw [← slot_seed]
  by_cases hi : i < 43
  · have h := z.property.2 i hi
    rw [listSeed_get _ _ hi] at h
    rw [slot,slot,dite_eq_left hi,dite_eq_left hi]
    have hc := (center_comparison ⟨i,hi⟩).le
    rw [abs_sub_comm] at hc
    exact (abs_sub_le _ ((center.getD i 0 : ℚ) : ℝ) _).trans
      ((add_le_add h hc).trans_eq (by norm_num [jetUnit]))
  simp only [slot,dite_eq_right hi,sub_self,abs_zero]
  positivity

def scalar (z : Printed) (i : ℕ) : CheckedScalar :=
  aroundDyad _ _ _ (printed_slot z i)

def frame (z : Printed) : CheckedPrefix :=
  let f := scalar z
  ⟨-checkedOne/2,f 0,f 1,f 2,f 3,f 4,f 5,f 6⟩

def operand (z : Printed) (j : ℕ) : CheckedQuad :=
  let f := scalar z
  let P := frame z
  ⟨f j,f (j+1),f (j+2)-f (j+1)*P.d,f (j+3)-f (j+1)*P.e⟩

def chart (z : Printed) : CheckedChart :=
  let f := scalar z
  let P := frame z
  let u := operand z 7
  let v := operand z 11
  let Y := u.plus v
  let r := -(f 19-f 16*P.e-f 17*P.d)/P.h
  let Z : CheckedQuad := ⟨checkedOne,r,f 16+r*P.u,f 17+r*P.v⟩
  let a := f 18-f 16*P.d
  let N : CheckedRows :=
    ⟨f 15-r,f 20-f 17*P.e-a*P.d-r*P.drop2,f 21-a*P.e-r*P.drop1,
      f 23,f 24,f 26-f 23*P.e-f 24*P.d⟩
  ⟨Z.b,Z.c,Z.d,(checkedPolar P Y Z).combine N 2 (-4),
    (checkedPolar P Y Y).combine (checkedPolar P u v) checkedOne (-4)⟩

theorem frame_value (z : Printed) : (frame z).val = seedPrefix z.val := rfl
theorem chart_value (z : Printed) : (chart z).val = seedChart z.val := rfl

theorem printed_residue (z : Printed) : (seedPrefix z.val).h < 0 := by
  have h : (frame z).h.negative = true := by
    change (frame reference).h.negative = true
    decide +kernel
  exact CheckedScalar.neg h

theorem printed_parallel (z : Printed) :
    GoodInfinity (seedChart z.val) (seedPrefix z.val) := by
  have h : ((chart z).parallelDet.nonzero &&
      ((chart z).lam (frame z)-(chart z).r).nonzero) = true := by
    change ((chart reference).parallelDet.nonzero &&
      ((chart reference).lam (frame reference)-(chart reference).r).nonzero) = true
    decide +kernel
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨CheckedScalar.ne ha,sub_ne_zero.mp (CheckedScalar.ne hb)⟩

#print axioms printed_parallel
end
end Ch10Closure.OriginalPencil
