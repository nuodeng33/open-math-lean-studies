module

public import StructureCompetition.Physical45.FreeKernel
public import StructureCompetition.Marks45.Ordinary

/-! NIL-PHYSICAL-44. Any marked program giving the active slots is a genuine exact ordinary program after four free readouts. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

open PencilSelection Marks45

namespace Center

variable (y : Center) {P : Physical45.Ambient} {r : ℝ} {z : Marks45.Chart}

def unadjusted (τ : ℝ) (z : Marks45.Chart) := Marks45.output y.t (C τ*X) z

def adjust (P : Physical45.Ambient) (r : ℝ) (z : Marks45.Chart) :=
  y.normalize P r - y.unadjusted (y.scale P r) z

def agrees (P : Physical45.Ambient) (r : ℝ) (z : Marks45.Chart) :=
  active y.a y.b y.c (y.scale P r) (y.unadjusted (y.scale P r) z) = (y.ordinaryPair P r).2

lemma adjust_degree (hl : lead P r ≠ 0) (z : Marks45.Chart) : (y.adjust P r z).natDegree ≤ 42 := by
  have h : Marks45.Head 44 (y.unadjusted (y.scale P r) z) :=
    (physical_inputs y.a y.b y.c _).full z
  obtain ⟨hd,hi,lo⟩ := y.normalized P r hl
  exact top_difference hd h.cap (hi.trans h.first.symm) (lo.trans h.zero.symm)

theorem adjust_iff (hl : lead P r ≠ 0) (hτ : y.scale P r ≠ 0) (z : Marks45.Chart) :
    y.agrees P r z ↔ y.adjust P r z ∈ early :=
  eq_comm.trans (active_iff y.a y.b y.c hτ (y.adjust_degree hl z))

lemma actual_restore (hl : lead P r ≠ 0) (z : Marks45.Chart) :
    restore y.t (C (y.scale P r)*X) z (y.adjust P r z) (lead P r) (-(r*shift P r)) =
      y.raw P r := by
  rw [restore,adjust,unadjusted,add_sub_cancel,←smul_eq_C_mul,map_smul,undo _ _ _ hl]

theorem actual_program (hl : lead P r ≠ 0) (hτ : y.scale P r ≠ 0)
    (hs : Strict z) (h : y.agrees P r z) :
    (y.raw P r).natDegree = 44 ∧ ∃ R, Program initial 7 R ∧ y.raw P r ∈ R := by
  rw [←y.actual_restore hl z]
  exact physical_restore y.a y.b y.c (y.scale P r) hs ((y.adjust_iff hl hτ z).mp h) hl _

theorem actual_image (hl : lead P r ≠ 0) (hτ : y.scale P r ≠ 0)
    (hs : Strict z) (h : y.agrees P r z) :
    coefficients (y.raw P r) ∈ ordinaryImage ∩ allSevenImage := by
  rw [←y.actual_restore hl z]
  exact physical_image y.a y.b y.c (y.scale P r) hs ((y.adjust_iff hl hτ z).mp h) hl _

end Center

end
end StructureCompetition.Physical45
