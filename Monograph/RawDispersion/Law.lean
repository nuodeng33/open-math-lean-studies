module

public import DiffuseObstruction.Raw
public import Packing.PowerLaw

@[expose] public section
namespace MultiplicationBudget.RawDispersion
open CutRanks Variations Packing Packing.Scale DiffuseObstruction Polynomial SecondTerm Filter Finset
noncomputable section

open scoped BigOperators

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Coalesce repeated labels, preserving every convolution power exactly. -/
theorem support (x : ι → ℕ) :
    ∃ (S : Finset ℕ) (μ : S → ℝ), Probability μ ∧
      (∀ i : S, 0 < μ i ∧ μ i = atom x i.val) ∧
      (∀ a ∈ S, ∃ j, x j = a) ∧
      ∀ L z : ℕ, convolution (fun i : S => i.val) μ L z = atom (samples x L) z := by
  let S := univ.image x
  let e : ι → S := fun i => ⟨x i,mem_image_of_mem x (mem_univ i)⟩
  have onto (a : S) : ∃ j, e j = a := by
    obtain ⟨j,_,eq⟩ := mem_image.mp a.property
    exact ⟨j,Subtype.ext eq⟩
  refine ⟨S,freq e,⟨freq_nonneg e,?_⟩,?_,?_,?_⟩
  · simp only [freq,Fintype.expect_eq_sum_div_card,←sum_div]
    rw [sum_comm]
    simp [Fintype.card_ne_zero]
  · intro a
    constructor
    · obtain ⟨j,eq⟩ := onto a
      rw [freq,Fintype.expect_eq_sum_div_card,sum_boole]
      have p : 0 < #{i | e i = a} := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
      positivity
    · have iff (j : ι) : e j = a ↔ x j = a.val := Subtype.ext_iff
      simp only [freq,atom,iff]
  · intro a ha
    simpa using mem_image.mp ha
  exact fun L z => (push_samples (fun i : S => i.val) e L z).symm

end
end MultiplicationBudget.RawDispersion
