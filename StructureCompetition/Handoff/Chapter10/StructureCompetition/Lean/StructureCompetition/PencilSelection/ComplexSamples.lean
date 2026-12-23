module

public import StructureCompetition.PencilSelection.TestScalar

/-!
# Complex roots of the sampled identities

ONE-DIRECTION.md §§2–3. The ten samples give an identity in the real
polynomial ring. Its evaluation at any complex argument forces the
same uniqueness without a separate numerical check.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {p q : ℝ[X]} {z : ℂ} {w : FullGauge ℝ} {u v : FullTrace ℝ}

theorem sample_zero_complex (hp : complexAt z p = 0) (hq : complexAt z q = 0)
    (j : Fin 10) : complexAt z (sampleTerm p q j) = 0 := by
  unfold sampleTerm
  split <;> simp only [map_mul,hp,hq,zero_mul]

theorem sample_unique_complex (hp : p.natDegree ≤ 7) (hq : q.natDegree ≤ 5)
    (hp₀ : p.eval 0 = 0) (hq₀ : q.eval 0 = 0) (h : (sampleMatrix p q).det ≠ 0)
    (hx : complexAt z p = 0) (hy : complexAt z q = 0) : z = 0 := by
  obtain ⟨c,hc⟩ := sample_identity hp hq hp₀ hq₀ h
  have he := congrArg (complexAt z) hc
  rw [map_sum,complexAt_X,Finset.sum_eq_zero (fun i _ => by
    rw [map_mul,sample_zero_complex hx hy,zero_mul])] at he
  exact he.symm

def complexTest (w : FullGauge ℝ) (p q : FullTrace ℝ) (z : ℂ) :=
  ((p.scalar Complex.ofRealHom).combine (q.scalar Complex.ofRealHom) 1 z).pass
    (w.scalar Complex.ofRealHom)

theorem complex_test_eq : complexTest w u v z ↔
    complexAt z (primary w u v) = 0 ∧ complexAt z (secondary w u v) = 0 := by
  have he : primary w u v = obstruction (w.scalar C).toGauge (wideLine u v).toTrace := rfl
  rw [he,secondary,show wideGauge w=w.scalar C from rfl,wide_as_scalar,
    scalar_primary,scalar_secondary,gauge_complex,scalar_combine,scalar_complex,
    scalar_complex,map_one,complexAt_X]
  rfl

theorem DistinctReadings.finite_complex (h : DistinctReadings w u v)
    (hp : u.pass w) (ht : complexTest w u v z) : z = 0 := by
  have he := h.invertible
  rw [readingMatrix_eq] at he
  obtain ⟨hr,hs⟩ := complex_test_eq.mp ht
  refine sample_unique_complex (primary_degree ..) (secondary_degree ..) ?_ ?_ he hr hs
  · rw [primary_eval,FullTrace.zero]
    exact hp.1
  rw [secondary_eval,FullTrace.zero]
  exact hp.2

end
end StructureCompetition.PencilSelection
