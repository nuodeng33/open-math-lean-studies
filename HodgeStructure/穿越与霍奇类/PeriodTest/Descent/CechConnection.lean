import RadialTrace

/-! Connect the factorial identity to the first Cech equation.
The trace hypothesis is on positive top forms only. -/
namespace RelativeDescent

open Finset
variable {V W K : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup K]
  {r : ℕ} {L : Layers V r} {x : ℕ → V}

structure Positive (B : Duality L W K) (C : Cone W) (e : W →+ K) (x : ℕ → V) : Prop where
  degrees : ∀ k, 1 ≤ k → k ≤ r+2 → L.inRow 0 k (x k)
  closed : ∀ k, 1 ≤ k → k ≤ r+2 → L.c (x k) = 0
  cartan : ∀ k a, B.test (k+1) a → C.i (C.d a) = (k+1) • a - C.d (C.i a)
  evalD : ∀ k, k+2 ≤ r+2 → ∀ a, B.test (k+1) a →
    B.eval (k+1) (x (k+1)) (B.d a) = e (C.integral k (C.d a))
  evalT : ∀ k, k+2 ≤ r+2 → ∀ a, B.test (k+1) a →
    B.eval (k+2) (x (k+2)) (B.t a) = e (C.integral (k+1) (C.t a))
  stokes : ∀ k a, B.test (k+1) a → e (C.d (C.integral k a)) = 0

namespace Positive
variable {B : Duality L W K} {C : Cone W} {e : W →+ K}
  (h : Positive B C e x)
include h

theorem integrate (k : ℕ) (a : W) (ha : B.test (k+1) a) :
    e (C.integral k (C.d a)) = e (C.integral (k+1) (C.t a)) := by
  apply sub_eq_zero.mp
  rw [← map_sub, C.reduce _ _ (h.cartan _ _ ha), map_neg, h.stokes _ _ ha, neg_zero]

theorem polar : PolarData B x := by
  refine ⟨h.degrees, h.closed, ?_⟩
  intro k hk he a ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [h.evalD j he a ha, h.evalT j he a ha]
  exact h.integrate _ _ ha

theorem descent : ∃ z, Partial L x z r := L.construct x h.polar.initial r le_rfl

end Positive

/-- A genuine terminal equality is part of the output. -/
structure Supported (L : Layers V r) (a : ℕ → V) : Prop where
  closed : L.c (a 0) = 0
  links : ∀ p, p < r → L.c (a (p+1)) = -L.d (a p)
  endStep : L.d (a r) = 0
  location : ∀ p, p ≤ r → ∃ v, L.inRow p 1 v ∧ L.t v = a p

theorem boundary {B : Duality L W K} {C : Cone W} {e : W →+ K}
    (h : Positive B C e x) (pos : 1 ≤ r) (z : Grid V) (sol : Partial L x z r) :
    Supported L (fun p ↦ L.t (z p 1)) := by
  constructor
  · rw [sol.origin, L.ct, h.closed 1 le_rfl (by omega), map_zero]
  · intro p hp
    exact L.boundaryStep _ _ (sol.solved p 1 hp le_rfl (by omega))
  · exact L.boundaryEnd _ (L.terminal _ pos _ sol)
  · exact fun p hp ↦ ⟨_, sol.degrees p 1 hp le_rfl (by omega), rfl⟩

end RelativeDescent
