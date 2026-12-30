import GlyphProfiles

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem distribute (b : I → ℤ) (hb : ∀ i, 0 ≤ b i) (s : Finset I)
    (r : ℤ) (hr : 0 ≤ r) (hu : r ≤ ∑ i ∈ s, b i) :
    ∃ g : I → ℤ, (∀ i, 0 ≤ g i ∧ g i ≤ b i) ∧ (∑ i ∈ s, g i) = r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    simp only [sum_empty] at hu
    exact ⟨fun _ => 0, fun i => ⟨le_refl _,hb i⟩, by rw [sum_empty]; omega⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at hu
    have hp := hb i
    have hs : 0 ≤ ∑ j ∈ s, b j := sum_nonneg (fun j _ => hb j)
    obtain ⟨g,hg,he⟩ := ih (r-min r (b i)) (by omega) (by omega)
    let f (j : I) := if j = i then min r (b i) else g j
    refine ⟨f,?_,?_⟩
    · intro j
      by_cases hh : j = i
      · subst j
        simp only [f,ite_true]
        omega
      · simpa only [f,ite_eq_right hh] using hg j
    · have hf : (∑ j ∈ s, f j) = (∑ j ∈ s, g j) := by
        refine sum_congr rfl ?_
        intro j hj
        exact ite_eq_right (ne_of_mem_of_not_mem hj hi)
      rw [sum_insert hi,hf,he,show f i = min r (b i) from ite_eq_left rfl]
      omega

theorem fillOld (b : I → ℤ) (hb : ∀ i, 0 ≤ b i) (r : ℤ) (hr : 0 ≤ r)
    (hu : r ≤ 2*∑ i, b i) :
    ∃ u d p : I → ℤ, (∀ i, 0 ≤ u i ∧ 0 ≤ d i ∧ 0 ≤ p i ∧ u i+d i+p i = b i) ∧
      (∑ i, (d i+2*p i)) = r := by
  rw [mul_sum] at hu
  obtain ⟨g,hg,he⟩ := distribute (fun i => 2*b i) (by intro i; linarith [hb i])
    univ r hr hu
  refine ⟨fun i => b i - g i + g i / 2, fun i => g i % 2, fun i => g i / 2,?_,?_⟩
  · intro i
    have h := hg i
    dsimp at h ⊢
    omega
  · rw [←he]
    apply sum_congr rfl
    intro i _
    dsimp
    omega

end
end FiniteHodge
