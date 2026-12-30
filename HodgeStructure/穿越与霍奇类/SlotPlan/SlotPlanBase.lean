import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace SlotPlan

def mag (c : ℤ) := max c (-c)

structure Row where
  u : ℤ
  v : ℤ
  c : ℤ
  hu : 0 ≤ u
  hv : 0 ≤ v

def lo (r : Row) := max 0 (max (r.c - r.v) (-r.c - r.u))
def front (r : Row) := mag r.c
def back (r : Row) := mag (r.c + r.u - r.v) - r.u - r.v

theorem local_triangle (r : Row) : front r + back r ≤ 2 * lo r := by
  have hu := r.hu
  have hv := r.hv
  unfold front back mag lo
  omega

theorem local_parity (r : Row) :
    front r % 2 = r.c % 2 ∧ back r % 2 = r.c % 2 := by
  unfold front back mag
  omega

theorem single_side (r : Row) :
    r.u = 0 ∨ r.v = 0 → front r + back r = 2 * lo r := by
  have hu := r.hu
  have hv := r.hv
  unfold front back mag lo
  omega

end SlotPlan
