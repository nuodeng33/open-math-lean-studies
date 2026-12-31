import OddWorst
import OddCyclic

namespace OddSource

/-- All claims are about words and integer spectra only. -/
theorem sharp {q : ℤ} (hq : 6 ≤ q) :
    Primitive (neighbors q) ∧
    (∀ d ∈ neighbors q, 1 ≤ d ∧ d ≤ 2*q+1) ∧
    Word (neighbors q) 1 (2*q-1) (4*q^2-2*q-1) ∧
    (∀ l w, Word (neighbors q) 1 l w → 2*q-1 ≤ l ∧ 4*q^2-2*q-1 ≤ w) ∧
    ∀ S : Set ℤ, Primitive S → (∀ d ∈ S, 1 ≤ d ∧ d ≤ 2*q+2) →
      Covers S (2*q-1) (4*q^2-2*q-1) ∧ (Strict S q ↔ S ≠ neighbors q) := by
  have h := reachNeighbors (q := q) (by omega)
  refine ⟨necessary h, ?_, h, fun _ _ hw => lowerNeighbors (by omega) hw,
    fun _ hp hb => simultaneous hq hp hb⟩
  intro d hd
  rcases (show d = 2*q-1 ∨ d = 2*q+1 from hd) with he|he <;> omega

theorem reduceThree (s : Slices (Fin 3)) (h : reads (Set.range (fun i => fourRows i)) s.z) :
    ∀ i j, s.a i j = 0 := s.full _ h fullThree

theorem reduceFive (s : Slices (Fin 5)) (h : reads (Set.range (fun i => fiveRows i)) s.z) :
    ∀ i j, s.a i j = 0 := s.full _ h fullFive

end OddSource
