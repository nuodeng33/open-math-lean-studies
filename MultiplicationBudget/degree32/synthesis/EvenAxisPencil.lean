import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

namespace MF25.EvenAxisPencil
open Polynomial
variable {R : Type*} [CommRing R]

/-- Killing the primitive terminal value sets its polynomial coordinate to zero,
even over coefficient rings with nilpotents. -/
theorem mem_constant_iff (I : Ideal R[X]) (hx : X ∈ I) (f : R[X]) :
    f ∈ I ↔ C (f.coeff 0) ∈ I := by
  obtain ⟨g,hg⟩ := (X_dvd_sub_C : X ∣ f - C (f.coeff 0))
  have hd : f-C (f.coeff 0) ∈ I := hg ▸ I.mul_mem_right g hx
  constructor
  · intro hf
    simpa using I.sub_mem hf hd
  · intro hc
    simpa using I.add_mem hd hc

theorem terminal_ideals (f g : R[X]) :
    Ideal.span ({X,f,g} : Set R[X]) =
    Ideal.span ({X,C (f.coeff 0),C (g.coeff 0)} : Set R[X]) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    have hx : X ∈ Ideal.span ({X,C (f.coeff 0),C (g.coeff 0)} : Set R[X]) :=
      Ideal.subset_span (by simp)
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with h|h|h
    · simpa [h] using hx
    · rw [h]
      apply (mem_constant_iff _ hx _).mpr
      exact Ideal.subset_span (by simp)
    · rw [h]
      apply (mem_constant_iff _ hx _).mpr
      exact Ideal.subset_span (by simp)
  · apply Ideal.span_le.mpr
    have hx : X ∈ Ideal.span ({X,f,g} : Set R[X]) := Ideal.subset_span (by simp)
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with h|h|h
    · simpa [h] using hx
    · rw [h]
      apply (mem_constant_iff _ hx _).mp
      exact Ideal.subset_span (by simp)
    · rw [h]
      apply (mem_constant_iff _ hx _).mp
      exact Ideal.subset_span (by simp)

#print axioms terminal_ideals
end MF25.EvenAxisPencil
