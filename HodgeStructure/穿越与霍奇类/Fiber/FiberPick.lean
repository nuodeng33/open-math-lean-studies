import FiberCoeff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace TraceLimit

variable {F : Type*} [Field F] [CharZero F]

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [CharZero F] [Fintype I] in
theorem isolate (K : Submodule F (I → F)) (i : I)
    (sep : ∀ j, j ≠ i → ∃ σ : I → F, σ i ≠ σ j ∧ ∀ x ∈ K, σ*x ∈ K)
    (x : I → F) (hx : x ∈ K) (hi : x i ≠ 0) (s : Finset I) :
    ∃ y ∈ K, y i ≠ 0 ∧ ∀ j ∈ s, j ≠ i → y j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,hi,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨y,hy,hyi,hyj⟩ := ih
    by_cases ha : a = i
    · subst a
      refine ⟨y,hy,hyi,fun j hj hji => hyj j ?_ hji⟩
      exact (mem_insert.mp hj).resolve_left hji
    obtain ⟨σ,hσ,hs⟩ := sep a ha
    refine ⟨σ*y - (σ a) • y,K.sub_mem (hs y hy) (K.smul_mem _ hy),?_,?_⟩
    · simpa [sub_mul] using mul_ne_zero (sub_ne_zero.mpr hσ) hyi
    · intro j hj hji
      rcases mem_insert.mp hj with h|h
      · subst j
        simp
      · simp [hyj j h hji]

omit [CharZero F] in
theorem getLine (K : Submodule F (I → F)) (i : I)
    (sep : ∀ j, j ≠ i → ∃ σ : I → F, σ i ≠ σ j ∧ ∀ x ∈ K, σ*x ∈ K)
    (x : I → F) (hx : x ∈ K) (hi : x i ≠ 0) :
    Pi.single i (1:F) ∈ K := by
  obtain ⟨y,hy,hyi,hyj⟩ := isolate K i sep x hx hi univ
  have h : Pi.single i (1:F) = (y i)⁻¹ • y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [hyi]
    · simp [hj,hyj j (mem_univ j) hj]
  rw [h]
  exact K.smul_mem _ hy

end TraceLimit
