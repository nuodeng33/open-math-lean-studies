import BranchNormBlock

namespace BranchNorm

variable {R ι : Type*} [CommRing R] [Fintype ι]

theorem normalize {s u : R} (b : ι → R)
    (hu : IsUnit u) (hs : s^2 - u ∈ Ideal.span (Set.range b)) :
    ∃ h : ι → R, u * (1 + ∑ i, h i * b i) = s^2 := by
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨t, ht⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
  refine ⟨fun i => z * t i, ?_⟩
  have he : ∑ i, z * t i * b i = z * (s^2-u) := by
    rw [← ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc z _ _)
  rw [he, mul_add, mul_one, ← mul_assoc u z, hz, one_mul]
  ring

theorem scaled {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {x c : R} (hx : x - 1 ∈ I) (hc : IsUnit c) :
    IsUnit (x*c) ∧ x*c - c ∈ I := by
  refine ⟨(near_unit hi hx).mul hc, ?_⟩
  rw [← sub_one_mul]
  exact I.mul_mem_right _ hx

theorem corrected_product {x y c d : ι → R} {s u : R}
    (has : (∏ i, c i * d i) * u = s^2)
    (hmod : (∏ i, x i * y i) = u * (∏ i, y i)^2) :
    (∏ i, x i * c i * (y i * d i)) = (s * ∏ i, y i)^2 := by
  have he : (∏ i, x i * c i * (y i * d i)) =
      (∏ i, c i * d i) * (∏ i, x i * y i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [he, hmod, ← mul_assoc, has, mul_pow]

end BranchNorm
