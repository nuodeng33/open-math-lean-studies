import LumenIncidence

set_option maxHeartbeats 750000
namespace KSLumen

open Module
noncomputable section
variable {B J : Type} [AddCommGroup B] [Module ℚ B] [Fintype J]

theorem separates {b : J → B} (h : FreeSum b) : Function.Injective b := by
  exact fun _ _ he => (lifted h).injective (congrArg lift he)

theorem one_of_two {b : J → B} (h : FreeSum b) (i j k l : J)
    (he : b i + b j = b k + b l) : k = i ∨ k = j := by
  classical
  let c : J → ℚ := fun p =>
    ((if i = p then 1 else 0) + (if j = p then 1 else 0)) -
      ((if k = p then 1 else 0) + (if l = p then 1 else 0))
  have h0 : (∑ p, c p • lift (b p)) = 0 := by
    simp only [c, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact sub_eq_zero.mpr (Prod.ext rfl he)
  have hk := Fintype.linearIndependent_iff.mp (lifted h) c h0 k
  by_cases hi : i = k
  · exact Or.inl hi.symm
  by_cases hj : j = k
  · exact Or.inr hj.symm
  by_cases hl : l = k <;> simp [c, hi, hj, hl] at hk

theorem support [DecidableEq B] {b : J → B} (h : FreeSum b)
    {S : Finset B} (i j : J) (hS : ∀ k, b k ∈ S)
    (hS' : ∀ k, b i + b j - b k ∈ S) :
    2*Fintype.card J ≤ S.card+2 := by
  classical
  let f : J → B := fun k => b i + b j - b k
  let A := Finset.univ.image b
  let C := Finset.univ.image f
  have h1 : A.card = Fintype.card J := by
    rw [show A = Finset.univ.image b from rfl, Finset.card_image_of_injective _ (separates h)]
    exact Finset.card_univ
  have h2 : C.card = Fintype.card J := by
    have hf : Function.Injective f := by
      intro k l hh
      exact separates h (sub_right_inj.mp hh)
    rw [show C = Finset.univ.image f from rfl, Finset.card_image_of_injective _ hf]
    exact Finset.card_univ
  have hu : A ∪ C ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact hS k
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact hS' k
  have hi : A ∩ C ⊆ ({b i,b j} : Finset B) := by
    intro x hx
    obtain ⟨ha,hc⟩ := Finset.mem_inter.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hc
    have hh : b i + b j = b k + b l := sub_eq_iff_eq_add.mp hl
    rcases one_of_two h i j k l hh with rfl|rfl <;> simp
  have hc : (A ∩ C).card ≤ 2 := by
    apply (Finset.card_le_card hi).trans
    have eq := Finset.card_insert_le (b i) ({b j} : Finset B)
    simpa using eq
  have h3 := Finset.card_le_card hu
  have h4 := Finset.card_union_add_card_inter A C
  omega

end

end KSLumen