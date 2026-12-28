module

public import LogRank.HalfScale

/-! The averaged shift theorem gives both one-variable
inequalities at full scale, including the extrapolated points. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

def endsV (p q : Vec r) (i : Bool) := if i then q else p

theorem center_ends (p q : Vec r) (z : ℝ) :
    center (weights z) (endsV p q) = bar z p q := by
  ext i
  rw [center,weights_avg]
  rfl

theorem center_fixed (p : Vec r) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    center (weights z) (fun _ => p) = p :=
  funext fun _ => avg_const (weights_ok hz) _

theorem good_ends (hp : Good L p) (hp' : Good L p') (i) :
    Good L (endsV p p' i) := by cases i; exact hp; exact hp'

theorem bar_good (hp : Good L p) (hp' : Good L p') (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Good L (bar z p p') :=
  (center_ends _ _ _).symm ▸ center_good (weights_ok hz) (good_ends hp hp')

variable {a : X → Vec r}

omit [Fintype X] [DecidableEq X] in
theorem polar_ends (hq : q ∈ polar a) (hq' : q' ∈ polar a) (i) :
    endsV q q' i ∈ polar a := by cases i; exact hq; exact hq'

omit [Fintype X] [DecidableEq X] in
theorem bar_polar (hq : q ∈ polar a) (hq' : q' ∈ polar a) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    bar z q q' ∈ polar a := by
  rw [← center_ends]
  exact polar_right (polar_ends hq hq') (weights_ok hz)

theorem row_convex (hp : Good L p) (hp' : Good L p') (hq : q ∈ L) (hu : unit q)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    U L (bar z p p') q ≤ (1-z)*U L p q + z*U L p' q := by
  have h := (abs_nonneg _).trans (shift_bound (weights_ok hz) (good_ends hp hp')
    (fun _ => hu) (fun _ => hq))
  rw [center_fixed q hz,center_ends,avg_const (weights_ok hz),weights_avg,sub_nonneg] at h
  exact h

omit [Fintype X] [DecidableEq X] in
theorem col_concave (hp : Good (polar a) p) (hq : q ∈ polar a) (hq' : q' ∈ polar a)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (1-z)*U (polar a) p q + z*U (polar a) p q' ≤ U (polar a) p (bar z q q') := by
  have h := (abs_nonneg _).trans (shift_bound (weights_ok hz) (fun _ => hp)
    (fun i => (polar_ends hq hq' i).1) (polar_ends hq hq'))
  rw [center_fixed p hz,center_ends,avg_const (weights_ok hz),weights_avg,sub_nonneg] at h
  exact h

end LogRank.Corners
