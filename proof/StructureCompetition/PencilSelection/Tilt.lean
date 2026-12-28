module

public import StructureCompetition.PencilSelection.LocalEnd

/-!
# A tilted parallel pair

PENCIL-SELECTION.md §3. For the direction G+sF put s=w²u,
with positions m±1/w. Cross-multiply each scaled entry by the
other position's divisor. Both the mean and the divided difference
are then polynomial, even when w vanishes.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def Entry.tiltMean (M N : Entry) (k u w : ℝ) :=
  (M.scale k).offset N (w^2*u)

def Entry.tiltDiff (M N : Entry) (k u : ℝ) :=
  (N.scale k).offset M u

theorem tilted_plus (M N : Entry) (k u w : ℝ) :
    (M.tiltMean N k u w).offset (M.tiltDiff N k u) w = (M.offset N w).scale (k+w*u) := by
  simp only [Entry.tiltMean,Entry.tiltDiff,Entry.offset,Entry.scale]
  congr 1
  · ring
  · module
  · module
  ring

theorem tilted_minus (M N : Entry) (k u w : ℝ) :
    (M.tiltMean N k u w).offset (M.tiltDiff N k u) (-w) =
      (M.offset N (-w)).scale (k-w*u) := by
  simpa only [Entry.tiltMean,neg_sq,neg_mul,sub_eq_add_neg] using tilted_plus M N k u (-w)

def factorAt (s x : ℝ) := 1-s*x

def Chart.tiltM (D : Chart) (P : Prefix) (m w u : ℝ) : Entry :=
  (D.mean P m w).tiltMean (D.change P m) (factorAt (w^2*u) m) u w

def Chart.tiltN (D : Chart) (P : Prefix) (m w u : ℝ) : Entry :=
  (D.mean P m w).tiltDiff (D.change P m) (factorAt (w^2*u) m) u

def Chart.leftE (D : Chart) (P : Prefix) (m w u : ℝ) : Entry :=
  (D.tiltM P m w u).offset (D.tiltN P m w u) w

def Chart.rightE (D : Chart) (P : Prefix) (m w u : ℝ) : Entry :=
  (D.tiltM P m w u).offset (D.tiltN P m w u) (-w)

variable (D : Chart) (P : Prefix) (m u : ℝ) {w : ℝ}

theorem Entry.scale_twice (E : Entry) (a b : ℝ) :
    (E.scale a).scale b = E.scale (a*b) := by
  simp only [Entry.scale,smul_smul,mul_comm b a,mul_left_comm b a,mul_assoc]

theorem leftE_fiber (hw : w ≠ 0) :
    D.leftE P m w u =
      (D.fiber P (m+1/w)).scale (w^2*factorAt (w^2*u) (m-1/w)) := by
  rw [Chart.leftE,Chart.tiltM,Chart.tiltN,tilted_plus,
    show factorAt (w^2*u) m+w*u = factorAt (w^2*u) (m-1/w) by
      unfold factorAt; field_simp; ring,← Chart.atPlus,plus_scale D P m hw,Entry.scale_twice]

theorem rightE_fiber (hw : w ≠ 0) :
    D.rightE P m w u =
      (D.fiber P (m-1/w)).scale (w^2*factorAt (w^2*u) (m+1/w)) := by
  rw [Chart.rightE,Chart.tiltM,Chart.tiltN,tilted_minus,
    show factorAt (w^2*u) m-w*u = factorAt (w^2*u) (m+1/w) by
      unfold factorAt; field_simp; ring,← Chart.atMinus,minus_scale D P m hw,Entry.scale_twice]

theorem untilted (w : ℝ) :
    D.tiltM P m w 0 = D.mean P m w ∧ D.tiltN P m w 0 = D.change P m := by
  simp [Chart.tiltM,Chart.tiltN,Entry.tiltMean,Entry.tiltDiff,factorAt,
    offset_zero,Entry.scale]

end
end StructureCompetition.PencilSelection
