module

public import StructureCompetition.PencilSelection.CheckedScalar

/-!
# Enclosures for the normalized prefix

PENCIL-SELECTION.md §1. Each input coordinate ranges over the full
closed parameter box. The checking formulas have the exact values
of the polynomial prefix, including the residual h.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev InBox := {x : SeedVector // x ∈ jetBox seedCenter}

def midSeed : InBox := ⟨seedCenter,box_center _⟩

theorem slot_seed (i : ℕ) : slot i seedCenter = jetScalar (jetSeed[i]?.getD 0) := by
  by_cases hi : i < 43
  · rw [slot,dite_eq_left hi]
    rfl
  have he : jetSeed.length ≤ i := jetSeed_ok.1.trans_le (by omega)
  rw [slot,dite_eq_right hi,List.getElem?_eq_none he]
  simp [jetScalar]

theorem slot_in_range (z : InBox) (i : ℕ) :
    |slot i z.val-jetScalar (jetSeed[i]?.getD 0)| ≤ ((2^124:ℕ):ℝ)/jetUnit := by
  rw [← slot_seed,← slot_sub]
  have ht : ‖z.val-seedCenter‖ ≤ jetRadius := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp z.property
  exact ((slot_abs _ _).trans ht).trans_eq (by norm_num [jetRadius,jetUnit])

def checkedSlot (z : InBox) (i : ℕ) :=
  aroundDyad _ _ _ (slot_in_range z i)

structure CheckedPrefix where
  d : CheckedScalar
  e : CheckedScalar
  h6 : CheckedScalar
  h5 : CheckedScalar
  h4 : CheckedScalar
  h3 : CheckedScalar
  h2 : CheckedScalar
  h1 : CheckedScalar

def CheckedPrefix.val (a : CheckedPrefix) : Prefix :=
  ⟨a.d.val,a.e.val,a.h6.val,a.h5.val,a.h4.val,a.h3.val,a.h2.val,a.h1.val⟩

def checkedOne : CheckedScalar := ⟨1,⟨jetUnit,0,true⟩,by intro _;simp⟩

def checkedPrefix (z : InBox) : CheckedPrefix :=
  let f := checkedSlot z
  ⟨-checkedOne/2,f 0,f 1,f 2,f 3,f 4,f 5,f 6⟩

def CheckedPrefix.u (P : CheckedPrefix) := P.h6-2*P.d
def CheckedPrefix.v (P : CheckedPrefix) := P.h5-2*P.e
def CheckedPrefix.h (P : CheckedPrefix) := P.h3-2*P.d*P.e-P.u*P.e-P.v*P.d
def CheckedPrefix.dropL (P : CheckedPrefix) := P.d.sq+P.u*P.d-P.h4
def CheckedPrefix.drop2 (P : CheckedPrefix) := P.e.sq+P.v*P.e-P.h2-P.dropL*P.d
def CheckedPrefix.drop1 (P : CheckedPrefix) := -P.h1-P.dropL*P.e

theorem checkedPrefix_val (z : InBox) : (checkedPrefix z).val = seedPrefix z.val := rfl
theorem CheckedPrefix.read_u (P : CheckedPrefix) : P.u.val = P.val.u := rfl
theorem CheckedPrefix.read_v (P : CheckedPrefix) : P.v.val = P.val.v := rfl
theorem CheckedPrefix.read_h (P : CheckedPrefix) : P.h.val = P.val.h := rfl

theorem checked_negative (z : InBox) : (checkedPrefix z).h.negative = true := by
  change (checkedPrefix midSeed).h.negative = true
  decide +kernel

end
end StructureCompetition.PencilSelection
