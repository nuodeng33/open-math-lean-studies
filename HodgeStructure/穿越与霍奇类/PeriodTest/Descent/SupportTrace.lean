import SupportTriangle

/-! The first Cech equation is solved by the trace identity, not
postulated as a vanishing. -/
namespace RelativeDescent
variable {V W K : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup K] {r : ℕ}

structure Duality (L : Layers V r) (W K : Type*) [AddCommGroup W] [AddCommGroup K] where
  d : W →+ W
  t : W →+ W
  test : ℕ → W → Prop
  eval : ℕ → V → W → K
  sum : ∀ k u v a, eval k (u+v) a = eval k u a + eval k v a
  stokes : ∀ k, 1 ≤ k → k+1 ≤ r+2 → ∀ u, L.inRow 0 k u → L.c u = 0 →
    ∀ a, test k a → eval k (L.d u) a = -eval k u (d a)
  exterior : ∀ k, 1 ≤ k → k+1 ≤ r+2 → ∀ u, L.inRow 0 (k+1) u → L.c u = 0 →
    ∀ a, test k a → eval k (L.t u) a = eval (k+1) u (t a)
  inject : ∀ k, 1 ≤ k → k+1 ≤ r+2 → ∀ u, L.inTarget 0 k u → L.c u = 0 →
    (∀ a, test k a → eval k u a = 0) → ∃ w, L.inRow 1 k w ∧ L.c w = u

/-- Exactness after testing only complementary positive-weight forms. -/
structure PolarData {L : Layers V r} (B : Duality L W K) (x : ℕ → V) : Prop where
  degrees : ∀ k, 1 ≤ k → k ≤ r+2 → L.inRow 0 k (x k)
  closed : ∀ k, 1 ≤ k → k ≤ r+2 → L.c (x k) = 0
  relation : ∀ k, 1 ≤ k → k+1 ≤ r+2 → ∀ a, B.test k a →
    B.eval k (x k) (B.d a) = B.eval (k+1) (x (k+1)) (B.t a)

namespace PolarData

variable {L : Layers V r} {B : Duality L W K} {x : ℕ → V} (h : PolarData B x)
include h

theorem pairing (k : ℕ) (hk : 1 ≤ k) (hi : k+1 ≤ r+2) (a : W) (ha : B.test k a) :
    B.eval k (L.step x k) a = 0 := by
  have r1 := h.degrees k hk (by omega)
  have r2 := h.degrees (k+1) (by omega) hi
  rw [Differential.step, B.sum, B.stokes k hk hi _ r1 (h.closed k hk (by omega)) a ha,
    B.exterior k hk hi _ r2 (h.closed _ (by omega) hi) a ha, h.relation k hk hi a ha,
    neg_add_cancel]

theorem firstStep (k : ℕ) (hk : 1 ≤ k) (hi : k+1 ≤ r+2) :
    ∃ z, L.inRow 1 k z ∧ L.c z = L.step x k := by
  apply B.inject k hk hi
  · exact L.stepFiltration _ _ _ hk hi (h.degrees _ hk (by omega))
      (h.degrees _ (by omega) hi)
  · rw [L.commute, Differential.step]
    simp only [h.closed k hk (by omega), h.closed (k+1) (by omega) hi, map_zero, add_zero]
  · exact h.pairing k hk hi

theorem initial : Initial L x := ⟨h.degrees, h.closed, h.firstStep⟩

end PolarData
end RelativeDescent
