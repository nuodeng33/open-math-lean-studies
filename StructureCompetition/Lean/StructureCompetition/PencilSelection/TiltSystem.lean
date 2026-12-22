module

public import StructureCompetition.PencilSelection.Tilt

/-!
# The last scalar equation in the reciprocal direction

PENCIL-SELECTION.md §3. At zero tilt recover the original
parallel equation for every separation. At zero inverse separation
this gives the affine equation in the midpoint.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def Chart.gapU (D : Chart) (P : Prefix) (m w u : ℝ) :=
  gapChange (D.tiltM P m w u) (D.tiltN P m w u) w

def Chart.sideU (D : Chart) (P : Prefix) (m w u : ℝ) :=
  (D.tiltN P m w u).z + D.gapU P m w u • P.displacement

def Chart.primary (D : Chart) (P : Prefix) (m w u : ℝ) :=
  cLeft (D.tiltN P m w u).b (D.tiltM P m w u).b (D.sideU P m w u)

def Chart.secondary (D : Chart) (P : Prefix) (m w u : ℝ) :=
  cRight (D.tiltN P m w u).b (D.tiltM P m w u).b (D.sideU P m w u)

def Chart.tiltEquation (D : Chart) (P : Prefix) (m w u : ℝ) :=
  let a := D.primary P m w u
  let b := D.secondary P m w u
  D.gapU P m w u - P.h/2*((D.tiltN P m w u).p*(a^2+w^2*b^2) + 2*(D.tiltM P m w u).p*a*b)

def Chart.leftSlope (D : Chart) (P : Prefix) (m w u : ℝ) :=
  D.primary P m w u + w*D.secondary P m w u

def Chart.rightSlope (D : Chart) (P : Prefix) (m w u : ℝ) :=
  D.primary P m w u - w*D.secondary P m w u

structure TiltGuard (D : Chart) (P : Prefix) (m w u : ℝ) : Prop where
  mean : 0 < (D.tiltM P m w u).p
  plus : 0 < (D.leftE P m w u).p
  minus : 0 < (D.rightE P m w u).p
  det : wedge (D.tiltN P m w u).b (D.tiltM P m w u).b ≠ 0
  left : 0 < factorAt (w^2*u) m - w*u
  right : 0 < factorAt (w^2*u) m + w*u

variable {D : Chart} {P : Prefix} {m w u : ℝ}

theorem GoodInfinity.tilt_initial (h : GoodInfinity D P) (m : ℝ) : TiltGuard D P m 0 0 := by
  obtain ⟨hm,ha,hb,hd⟩ := h.initial m
  obtain ⟨hx,hy⟩ := untilted D P m 0
  constructor
  · rwa [hx]
  · rwa [Chart.leftE,hx,hy,← Chart.atPlus]
  · rwa [Chart.rightE,hx,hy,← Chart.atMinus]
  · rwa [hx,hy]
  · simp [factorAt]
  simp [factorAt]

theorem GoodInfinity.tilt_affine (h : GoodInfinity D P) (hh : P.h ≠ 0) (m : ℝ) :
    D.tiltEquation P m 0 0 = D.midSlope P*m+D.midConstant P := by
  obtain ⟨hx,hy⟩ := untilted D P m 0
  rw [← h.affine hh m]
  simp only [Chart.tiltEquation,Chart.gapU,Chart.primary,Chart.secondary,Chart.sideU,
    Chart.lastEquation,Chart.middle,Chart.twist,Chart.sideRhs,Chart.gapD,hx,hy]

theorem TiltGuard.same (h : TiltGuard D P m w u) (he : D.tiltEquation P m w u = 0) :
    (D.leftE P m w u).error P (D.leftSlope P m w u) =
      (D.rightE P m w u).error P (D.rightSlope P m w u) := by
  have hs := solve_pair h.det (D.sideU P m w u)
  exact congrArg₂ (correct P)
    (line_difference P (D.primary P m w u) (D.secondary P m w u)
      h.mean.ne' h.plus.ne' h.minus.ne' hs)
    (height_difference P (D.primary P m w u) (D.secondary P m w u)
      h.mean.ne' h.plus.ne' h.minus.ne' he)

theorem TiltGuard.divisors (h : TiltGuard D P m w u) (hw : w ≠ 0) :
    0 < factorAt (w^2*u) (m+1/w) ∧ 0 < factorAt (w^2*u) (m-1/w) := by
  rw [show factorAt (w^2*u) (m+1/w) = factorAt (w^2*u) m - w*u by
    unfold factorAt; field_simp; ring,
    show factorAt (w^2*u) (m-1/w) = factorAt (w^2*u) m + w*u by
    unfold factorAt; field_simp; ring]
  exact ⟨h.left,h.right⟩

end
end StructureCompetition.PencilSelection
