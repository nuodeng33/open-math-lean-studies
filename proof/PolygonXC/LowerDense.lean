module

public import PolygonXC.LowerField
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin

/-!
# Algebraic independence in open sets

The coordinatewise rational translates of a single independent tuple remain independent,
and they are dense in the ambient product of real lines.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Lower

open MvPolynomial

private lemma rational_shift {I : Type} {t : I → ℝ} (h : AlgebraicIndependent ℚ t)
    (q : I → ℚ) : AlgebraicIndependent ℚ (fun i ↦ t i + (q i : ℝ)) := by
  let f : I → MvPolynomial I ℚ := fun i ↦ X i + C (q i)
  let g : I → MvPolynomial I ℚ := fun i ↦ X i - C (q i)
  have hf : AlgebraicIndependent ℚ f := by
    refine AlgebraicIndependent.of_aeval (x := g) ?_
    simpa [g, f] using algebraicIndependent_X I ℚ
  simpa [f] using h.aeval_of_algebraicIndependent hf

theorem independent_in_open {I : Type} [Fintype I] {S : Set (I → ℝ)}
    (hS : IsOpen S) (hne : S.Nonempty) :
    ∃ t ∈ S, AlgebraicIndependent ℚ t := by
  obtain ⟨a, ha⟩ := independent_exists (Fintype.card I)
  let t := a ∘ (Fintype.equivFin I)
  have ht : AlgebraicIndependent ℚ t := ha.comp _ (Fintype.equivFin I).injective
  let shift := fun x : I → ℝ ↦ t + x
  have hs : Function.Surjective shift := fun x ↦ ⟨x - t, by simp [shift]⟩
  have hd : DenseRange (fun q : I → ℚ ↦ fun i ↦ t i + (q i : ℝ)) :=
    hs.denseRange.comp (DenseRange.piMap (f := fun _ : I ↦ ((↑) : ℚ → ℝ))
      (fun _ ↦ Rat.denseRange_cast)) (continuous_const.add continuous_id)
  obtain ⟨q, hq⟩ := hd.exists_mem_open hS hne
  exact ⟨_, hq, rational_shift ht q⟩

end PolygonXC.Lower
