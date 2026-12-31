import CechConnection

/-! Comparison against prescribed tests. The geometric representative
in the positive subcomplex and the transposed boundary are inputs. -/
namespace RelativeDescent
open Finset
variable {V W K : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup K]
  {r : ℕ} {L : Layers V r} {x : ℕ → V}
  {B : Duality L W K} {C : Cone W} {e : W →+ K}

structure Test (D : GridAdjoint L.toDifferential W K) (C : Cone W)
    (e : W →+ K) (x : ℕ → V) where
  hor : W
  horizontal : C.i hor = 0
  first : ℕ → W
  zeroWt : ℕ → W
  cochain : Grid W
  triangular : ∀ p k, r+1 ≤ p+k → cochain p k = 0
  change : ∀ p k, GridAdjoint.atRow first p k -
    GridAdjoint.atCol (fun i ↦ D.starT (zeroWt i)) p k = D.adj cochain p k
  period : (∑ k ∈ range (r+2), D.B (x (k+1)) (first k)) = e (C.integral 0 (C.t hor))

namespace Test
variable {D : GridAdjoint L.toDifferential W K} (t : Test D C e x)

theorem matched (z : Grid V) (sol : Partial L x z r) (pos : 1 ≤ r) :
    e t.hor = ∑ p ∈ range (r+1), D.B (L.t (z p 1)) (t.zeroWt p) := by
  rw [← C.recover t.hor t.horizontal, ← t.period]
  exact D.transfer _ sol pos _ _ _ t.triangular t.change

end Test

theorem returnPairing (h : Positive B C e x) (pos : 1 ≤ r)
    (D : GridAdjoint L.toDifferential W K) :
    ∃ a : ℕ → V, Supported L a ∧
      ∀ t : Test D C e x, e t.hor = ∑ p ∈ range (r+1), D.B (a p) (t.zeroWt p) := by
  obtain ⟨z, sol⟩ := h.descent
  exact ⟨_, boundary h pos z sol, fun t ↦ t.matched _ sol pos⟩

end RelativeDescent
