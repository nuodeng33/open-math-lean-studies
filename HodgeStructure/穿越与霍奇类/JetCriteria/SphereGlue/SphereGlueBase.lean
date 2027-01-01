import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact ideals on the two sides of a split quadratic relation. -/
noncomputable section

namespace SphereGlue

variable {R K : Type*} [CommRing R]

def rows (f : K → R) : Ideal R := Ideal.span (Set.range f)

/-- Scheme-theoretic fiber cut out by f = 0 and z = 1. -/
def marked (f : K → R) (z : R) : Ideal R :=
  Ideal.span (insert (1 - z) (Set.range f))

theorem entry (f : K → R) (k : K) : f k ∈ rows f :=
  Ideal.subset_span (Set.mem_range_self k)

theorem marked_iff {f : K → R} {z x : R} (hz : z * (1 - z) ∈ rows f) :
    x ∈ marked f z ↔ z * x ∈ rows f := by
  constructor
  · intro hx
    obtain ⟨a,y,hy,rfl⟩ := Ideal.mem_span_insert.mp hx
    rw [mul_add, mul_left_comm z a]
    exact (rows f).add_mem ((rows f).mul_mem_left a hz) ((rows f).mul_mem_left z hy)
  · intro hx
    apply Ideal.mem_span_insert.mpr
    exact ⟨x,z*x,hx, by rw [mul_sub, mul_one, mul_comm z, sub_add_cancel]⟩

variable [Fintype K]

theorem equation {f : K → R} {z : R} (hz : z * (1 - z) ∈ rows f) :
    ∃ y : K → R, ∑ k, f k * y k = z * (1 - z) := by
  obtain ⟨y,hy⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  exact ⟨y, by simpa only [mul_comm] using hy⟩

end SphereGlue
