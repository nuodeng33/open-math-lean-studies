import BranchNormMove

namespace BranchNorm

variable {R ι : Type*} [CommRing R]

theorem block {I : Ideal R} (a b h : ι → R)
    (hi : I ≤ Ring.jacobson R)
    (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (s : Finset ι) :
    ∃ x y : ι → R,
      (∀ i ∈ s, x i - 1 ∈ I ∧ y i - 1 ∈ I ∧ x i * a i + y i * b i = a i + b i) ∧
      (∏ i ∈ s, x i * y i) = (1 + ∑ i ∈ s, h i * (a i + b i)) *
                               (∏ i ∈ s, y i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => 1, by simp⟩
  | @insert i s hn ih =>
      obtain ⟨x,y,hs,hprod⟩ := ih
      let u := 1 + ∑ j ∈ s, h j * (a j + b j)
      have hu : u - 1 ∈ I := by
        unfold u
        rw [add_sub_cancel_left]
        exact I.sum_mem fun j _ => I.mul_mem_left _ (I.add_mem (ha j) (hb j))
      obtain ⟨x₀,y₀,hx,hy,hsum,hxy⟩ := move hi (ha i) (hb i) hu (h i)
      refine ⟨Function.update x i x₀, Function.update y i y₀, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji|hjs
        · subst j
          simpa only [Function.update_self] using And.intro hx (And.intro hy hsum)
        · have hjn : j ≠ i := by rintro rfl; exact hn hjs
          simpa only [Function.update_of_ne hjn] using hs j hjs
      · have e : ∀ j ∈ s, j ≠ i := by
          rintro j hj rfl
          exact hn hj
        have ex : ∏ j ∈ s, Function.update x i x₀ j * Function.update y i y₀ j =
                  ∏ j ∈ s, x j * y j := by
          exact Finset.prod_congr rfl fun j hj => by simp only [Function.update_of_ne (e j hj)]
        have ey : ∏ j ∈ s, Function.update y i y₀ j = ∏ j ∈ s, y j := by
          exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (e j hj) _ _
        rw [Finset.prod_insert hn, Finset.sum_insert hn, Finset.prod_insert hn,
            ex, ey, Function.update_self, Function.update_self, hprod, ← mul_assoc]
        rw [hxy]
        unfold u
        ring

end BranchNorm
