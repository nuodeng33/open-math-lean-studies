import KSFinalGLower

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {I A : Type} [CommRing A] [Algebra ℚ A]

/-- The permitted coordinates can be tied across different samples.
    The result tests all rational tensors of the standard representation
    against actual normalized real frames. -/
theorem exact_domain [Finite I] (s : Shape m r) (D : Domain I A) :
    (∃ F : Frames s D, Frames.detect s D F) ↔ enough m A := by
  constructor
  · rintro ⟨F,h⟩
    exact F.necessary h
  intro h
  have ha : Nontrivial A := by
    by_contra! hn
    have ht := h inferInstance
    rw [Module.finrank_zero_of_subsingleton] at ht
    omega
  obtain ⟨t⟩ := chart_exists h
  obtain ⟨u,x,y,hv,hF⟩ := (t.punctured s D).exists
  exact ⟨t.frames s D u x y hv,hF⟩

theorem threshold (s : Shape m r) : (Fintype.card (Axis m r)+1)/2 = m+1 := by
  rw [cardinality]
  have h := s.lo
  have h' := s.hi
  omega

theorem tied_law [Finite I] (s : Shape m r) (B : Subalgebra ℚ (I → ℝ))
    [FiniteDimensional ℚ B] :
    (∃ F : Frames s (Domain.tied B), Frames.detect s (Domain.tied B) F) ↔
    (Fintype.card (Axis m r) + 1) / 2 ≤ Module.finrank ℚ B := by
  rw [exact_domain,threshold s]
  exact ⟨fun hh => hh inferInstance,fun hh _ => hh⟩

theorem field_law [Fintype I] (s : Shape m r) (K : I → IntermediateField ℚ ℝ)
    [∀ i, FiniteDimensional ℚ (K i)] :
    (∃ F : Frames s (Domain.separate K), Frames.detect s (Domain.separate K) F) ↔
    (Fintype.card (Axis m r) + 1) / 2 ≤ ∑ i, Module.finrank ℚ (K i) := by
  rw [exact_domain,threshold s]
  have he : Module.finrank ℚ (Domain.Bundle K) = ∑ i, Module.finrank ℚ (K i) :=
    Module.finrank_pi_fintype ℚ
  exact ⟨fun hh => he ▸ hh inferInstance,fun hh _ => he.symm ▸ hh⟩

theorem rank_twenty_one [Fintype I] (s : Shape 10 9) (K : I → IntermediateField ℚ ℝ)
    [∀ i, FiniteDimensional ℚ (K i)] :
    (∃ F : Frames s (Domain.separate K), Frames.detect s (Domain.separate K) F) ↔
    11 ≤ ∑ i, Module.finrank ℚ (K i) := by
  rw [field_law,threshold s]

end Standard
end
end KSFinal
