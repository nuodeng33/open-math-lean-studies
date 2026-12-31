import Mathlib.Data.Nat.Basic

/-! Dimension checks on a source of a class supported on the boundary. -/
namespace PanelBoundary

structure Bounds where
  n : ℕ
  e : ℕ
  M : ℕ
  s : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  cut : s + c = M
  lower : 0 < c
  proper : e < n
  polarized : v ≤ u
  near : v ≤ e
  inside : u ≤ n
  room : n < M
  detected : M+n-1-v ≤ s+n-1

namespace Bounds

variable (x : Bounds)

def left := x.M + x.n - 1 - x.u
def right := x.M + x.n - 1 - x.v
def q := x.v + 1 - x.c
def r := x.u - x.c

theorem exactCut : 1 ≤ x.c ∧ x.c ≤ x.v ∧ x.c ≤ x.u := by
  have := x.detected
  have := x.lower
  have := x.near
  have := x.proper
  have := x.cut
  have := x.polarized
  omega

theorem degrees :
    1 ≤ x.q ∧ x.q ≤ x.s ∧ x.r ≤ x.n ∧
    x.left + 1 + x.r = x.s + x.n ∧ x.right + x.q = x.s + x.n ∧
    x.M = (x.c-1) + ((x.q+1) + (x.s-x.q)) ∧
    (x.c-1) + (x.q+1) = x.v+1 := by
  unfold q r left right
  have := x.exactCut
  have := x.room
  have := x.inside
  have := x.polarized
  have := x.cut
  omega

theorem high (i j : ℕ) (hj : j ≤ x.s) (ht : x.right ≤ i+j) :
    x.n-x.e ≤ i := by
  have := x.near
  have := x.lower
  have := x.cut
  unfold right at ht
  omega

theorem misses (i j : ℕ) (hi : i < x.n-x.e) (hj : j ≤ x.s) :
    i+j < x.right := by
  apply Nat.lt_of_not_ge
  intro h
  exact (Nat.not_le_of_gt hi) (x.high i j hj h)

theorem survives (dimSing : ℕ) (hs : dimSing ≤ x.s+(x.n-x.e-1)) :
    dimSing < x.right := by
  have ht := x.proper
  have hh := x.misses (x.n-x.e-1) x.s (by omega) le_rfl
  omega

theorem projection {codim capacity k : ℕ} (hroom : codim+x.e+1 ≤ capacity)
    (hrank : k + capacity < x.M + codim) :
    k < x.s - x.q := by
  have := x.degrees
  have := x.near
  omega

end Bounds
end PanelBoundary
