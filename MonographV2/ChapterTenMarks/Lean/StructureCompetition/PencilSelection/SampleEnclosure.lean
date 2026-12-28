module

public import StructureCompetition.PencilSelection.CheckedReadings

/-!
# Interval arithmetic for every sample matrix entry

ONE-DIRECTION-SHARED.md §3. The gauge at the reference prefix has
zero cross coefficients, so the entries need only its three quartic
coefficients. The two tests themselves have no divisions.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def checkLeft (P : CheckedPrefix) (p : FullTrace CheckedScalar) :=
  checkedSide p.m p.a p.b p.c p.p p.i p.x (-P.u)

def checkRight (P : CheckedPrefix) (p : FullTrace CheckedScalar) :=
  checkedSide p.m p.a p.b p.d p.p p.j p.y (-P.v)

def checkPrimary (P : CheckedPrefix) (p : FullTrace CheckedScalar) :=
  let f := checkLeft P p
  let g := checkRight P p
  (f.a*g.b-g.a*f.b)*(f.b*g.c-g.b*f.c)-p.m*(f.a*g.c-g.a*f.c).sq

def checkSecondary (P : CheckedPrefix) (p : FullTrace CheckedScalar) :=
  let x := checkLeft P p
  let y := checkRight P p
  let z := checkedLast p (-P.h)
  (x.a*y.b-y.a*x.b)*z.c-(x.a*y.c-y.a*x.c)*z.b+(x.b*y.c-y.b*x.c)*z.a

def checkPower (x : CheckedScalar) : ℕ → CheckedScalar
  | 0 => checkedOne
  | n+1 => checkPower x n*x

def checkSample (z : InBox) (i j : ℕ) :=
  let t := exactDyad (sampleNumber i*2^222)
  let p := checkedLine (checkedHead z) (checkedLow z) t
  if j < 4 then checkPrimary (checkedPrefix z) p * checkPower t j
  else checkSecondary (checkedPrefix z) p * checkPower t (j-4)

theorem checkPrimary_val (P : CheckedPrefix) (p : FullTrace CheckedScalar) :
    (checkPrimary P p).val = obstruction (centerReadings P.val).toGauge (realTrace p).toTrace := by
  change _ = eliminate p.m.val
    (side p.m.val p.a.val p.b.val p.c.val p.p.val p.i.val p.x.val 0 0 0 (-P.u).val)
    (side p.m.val p.a.val p.b.val p.d.val p.p.val p.j.val p.y.val 0 0 0 (-P.v).val)
  rw [← real_side,← real_side]
  rfl

theorem checkSecondary_val (P : CheckedPrefix) (p : FullTrace CheckedScalar) :
    (checkSecondary P p).val = cubicTest (centerReadings P.val) (realTrace p) := by
  change _ = threeSides
    (side p.m.val p.a.val p.b.val p.c.val p.p.val p.i.val p.x.val 0 0 0 (-P.u).val)
    (side p.m.val p.a.val p.b.val p.d.val p.p.val p.j.val p.y.val 0 0 0 (-P.v).val)
    (lastSide (realTrace p).m (realTrace p).a (realTrace p).b (realTrace p).c
      (realTrace p).d (realTrace p).p (realTrace p).i (realTrace p).j (realTrace p).z
      0 0 0 0 (-P.h).val)
  rw [← real_side,← real_side,← real_last]
  rfl

theorem checkPower_val (x : CheckedScalar) (n : ℕ) : (checkPower x n).val = x.val^n := by
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih => rw [pow_succ,← ih];rfl

theorem scalar_mul (u v : CheckedScalar) : (u*v).val = u.val*v.val := rfl

theorem checkSample_val (z : InBox) (i j : ℕ) :
    (checkSample z i j).val =
      sampleCell (centerReadings (seedPrefix z.val)) (headReadings z.val) (lowReadings z.val) i j := by
  dsimp only [checkSample,sampleCell]
  split
  · rw [scalar_mul,checkPrimary_val,real_line,real_head,real_low,checkPower_val]
    rfl
  rw [scalar_mul,checkSecondary_val,real_line,real_head,real_low,checkPower_val]
  rfl

end
end StructureCompetition.PencilSelection
