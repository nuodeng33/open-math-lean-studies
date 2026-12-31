import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! The three differentials on an ambient sum of graded groups.
Rows are indexed by the number of exterior steps already taken.
The Cech degree in row p is r-p, the weight of slot k is -k. -/
namespace RelativeDescent

variable {V : Type*} [AddCommGroup V]

structure Differential (V : Type*) [AddCommGroup V] where
  c : V →+ V
  d : V →+ V
  t : V →+ V
  cd : ∀ x, c (d x) = d (c x)
  ct : ∀ x, c (t x) = t (c x)
  dd : ∀ x, d (d x) = 0
  tt : ∀ x, t (t x) = 0
  dt : ∀ x, d (t x) = -t (d x)

namespace Differential

variable (D : Differential V)

def step (x : ℕ → V) (k : ℕ) : V := D.d (x k) + D.t (x (k+1))

theorem stepStep (x : ℕ → V) (k : ℕ) : D.step (D.step x) k = 0 := by
  simp only [step, map_add, D.dd, D.dt, D.tt]
  abel

theorem commute (x : ℕ → V) (k : ℕ) :
    D.c (D.step x k) = D.step (fun i ↦ D.c (x i)) k := by
  rw [step, map_add, D.cd, D.ct]
  rfl

theorem cycles (x y : ℕ → V) (k : ℕ) (hk : D.c (y k) = D.step x k)
    (hk' : D.c (y (k+1)) = D.step x (k+1)) : D.c (D.step y k) = 0 := by
  rw [D.commute]
  change D.d (D.c (y k)) + D.t (D.c (y (k+1))) = 0
  rw [hk, hk']
  exact D.stepStep _ _

theorem boundaryStep (x y : ℕ → V) (hk : D.c (y 1) = D.step x 1) :
    D.c (D.t (y 1)) = -D.d (D.t (x 1)) := by
  rw [D.ct, hk, step, map_add, D.tt, D.dt]
  abel

theorem boundaryEnd (x : ℕ → V) (hz : D.step x 1 = 0) :
    D.d (D.t (x 1)) = 0 := by
  have h := congrArg D.t hz
  rw [step, map_add, D.tt, add_zero, map_zero] at h
  rw [D.dt, h, neg_zero]

end Differential

/-- inRow checks the degree and the pole layer. inTarget checks the
degree immediately before solving a Cech equation. -/
structure Layers (V : Type*) [AddCommGroup V] (r : ℕ) extends Differential V where
  inRow : ℕ → ℕ → V → Prop
  inTarget : ℕ → ℕ → V → Prop
  stepFiltration : ∀ p k (x : ℕ → V), 1 ≤ k → k+p+1 ≤ r+2 →
    inRow p k (x k) → inRow p (k+1) (x (k+1)) → inTarget p k (toDifferential.step x k)
  lowerExact : ∀ p k z, 1 ≤ p → p < r → 1 ≤ k → k+p+1 ≤ r+2 →
    inTarget p k z → c z = 0 → ∃ w, inRow (p+1) k w ∧ c w = z
  degreeZero : ∀ z, inTarget r 1 z → c z = 0 → z = 0

end RelativeDescent
