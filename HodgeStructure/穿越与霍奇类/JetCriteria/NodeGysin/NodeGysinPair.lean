import NodeGysinMoments

noncomputable section
namespace NodeGysin.Bundle
variable {R S : Type*} [CommRing R] [CommRing S] (M : Bundle R S)

theorem product_formula (c : ℕ → R) (u : S) (kill_x : u * M.ξ = 0) :
    M.push (M.expansion c (M.d + 1) * u) = c 0 * M.push u := by
  have zero : ∀ j : ℕ,
      M.pull (c (j+1)) * M.ξ ^ (j+1) * u = 0 := by
    intro j
    rw [pow_succ, mul_assoc, mul_assoc, mul_comm M.ξ u, kill_x, mul_zero, mul_zero]
  unfold expansion
  rw [Finset.sum_range_succ', add_mul, Finset.sum_mul, pow_zero, mul_one]
  have h : ∑ j ∈ Finset.range M.d, M.pull (c (j+1)) * M.ξ ^ (j+1) * u = 0 :=
    Finset.sum_eq_zero (fun j _ => zero j)
  rw [h, zero_add, M.pushmul]

/-- Equality of all tests, with arbitrary additive readout. -/
theorem products {Z : Type*} (f : R → Z) (u : S) (span : M.Spans)
    (ann : u * M.ξ = 0) :
    Set.range (fun z : S => f (M.push (z * u))) =
      Set.range (fun z : R => f (z * M.push u)) := by
  ext t
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨c,rfl⟩ := span z
    exact ⟨c 0, (congrArg f (M.product_formula c u ann)).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨M.pull z, congrArg f (M.pushmul z u)⟩

end NodeGysin.Bundle
