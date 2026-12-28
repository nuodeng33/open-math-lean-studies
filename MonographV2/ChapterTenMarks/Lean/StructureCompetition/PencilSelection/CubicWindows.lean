module

public import StructureCompetition.PencilSelection.CheckedCubic

/-!
# Two additional real positions with opposite signs

ONE-DIRECTION.md §2. Test the endpoints of two dyadic windows of
radius 2^-60. The same inequalities hold throughout the normalized
parameter box. Decimal approximations do not enter the root solver.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def leftCubic : ℤ :=
  -16157454196345468733996470248804508941574015320196113365014010706379
def rightCubic : ℤ :=
  13891479270168700891503276168820750890382255305303589080017788288776

def cubicEndpoints (z : InBox) (m : ℤ) :=
  let D := checkedChart z
  let P := checkedPrefix z
  ((D.atCubic P (exactDyad (m-rootMargin))).cubic P).positive &&
    ((D.atCubic P (exactDyad (m+rootMargin))).cubic P).negative

def cubicGuards (z : InBox) (a : CheckedScalar) :=
  let D := checkedChart z
  let P := checkedPrefix z
  let E := D.atCubic P a
  (32*E.p-1).positive && (E.slope (D.velocity P a) P).negative &&
    ((256*E.sep P).sq-1).positive

def cubicSigns (z : InBox) (x y : CheckedScalar) :=
  let D := checkedChart z
  let P := checkedPrefix z
  (16384*(D.atCubic P x).correction P-1).positive &&
    (16384*(D.atCubic P y).correction P+1).negative

theorem cubic_endpoints_ok (z : InBox) :
    cubicEndpoints z leftCubic = true ∧ cubicEndpoints z rightCubic = true := by
  change cubicEndpoints midSeed leftCubic = true ∧ cubicEndpoints midSeed rightCubic = true
  decide +kernel

theorem cubic_guards_ok (z : InBox) (x : rootWindow leftCubic) (y : rootWindow rightCubic) :
    cubicGuards z (rootScalar x) = true ∧ cubicGuards z (rootScalar y) = true ∧
      cubicSigns z (rootScalar x) (rootScalar y) = true := by
  change cubicGuards midSeed (rootScalar (rootMid leftCubic)) = true ∧
    cubicGuards midSeed (rootScalar (rootMid rightCubic)) = true ∧
    cubicSigns midSeed (rootScalar (rootMid leftCubic)) (rootScalar (rootMid rightCubic)) = true
  decide +kernel

theorem cubic_window_root (z : InBox) (m : ℤ) (he : cubicEndpoints z m = true) :
    ∃ t : rootWindow m, ((seedChart z.val).fiber (seedPrefix z.val) t.val).cubic
      (seedPrefix z.val) = 0 := by
  let P := seedPrefix z.val
  let D := seedChart z.val
  let f := fun t => (D.fiber P t).cubic P
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (D.cubic_derivative P t).continuousAt
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
  have hl : 0 < f (jetScalar (m-rootMargin)) := CheckedScalar.pos h₁
  have hu : f (jetScalar (m+rootMargin)) < 0 := CheckedScalar.neg h₂
  have hh := (rootMid m).property.1.trans (rootMid m).property.2
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc' hh hc.continuousOn ⟨hu.le,hl.le⟩
  exact ⟨⟨t,ht⟩,h⟩

end
end StructureCompetition.PencilSelection
