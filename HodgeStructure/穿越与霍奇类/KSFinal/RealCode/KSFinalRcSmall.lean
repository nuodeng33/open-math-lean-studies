import KSFinalRcSaturation

namespace KSFinal
namespace RealCode

open RealPairs

/-- On a request of total height two at all vertices, the only positive
distributions are one row of height two or two rows of height one. -/
theorem two_distribution {κ : Type*} [Fintype κ] (k : Counts κ)
    (h : ∑ l, k l = 2) :
    (∃ i, k i = 2 ∧ ∀ j, j ≠ i → k j = 0) ∨
    (∃ i j, i ≠ j ∧ k i = 1 ∧ k j = 1 ∧ ∀ z, z ≠ i → z ≠ j → k z = 0) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, 0 < k i := by
    by_contra! hz
    have e : ∑ j, k j = 0 :=
      Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hz j)
    omega
  have hi' : k i ≤ 2 := by
    rw [← h]
    exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have two (j : κ) (n : i ≠ j) : k i + k j ≤ 2 := by
    calc
      _ = ∑ a ∈ ({i,j} : Finset κ), k a := by simp [n]
      _ ≤ ∑ a, k a := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = 2 := h
  by_cases m : k i = 2
  · left
    exact ⟨i,m,fun j n => by have := two j n.symm; omega⟩
  obtain ⟨j,n,hj⟩ : ∃ j, i ≠ j ∧ 0 < k j := by
    by_contra! z
    have t : ∑ j, k j = k i := Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ n => Nat.eq_zero_of_le_zero (z j n.symm))
    omega
  right
  have := two j n
  refine ⟨i,j,n,by omega,by omega,?_⟩
  intro z a b
  have t : k z + (k i + k j) ≤ 2 := by
    calc
      _ = ∑ x ∈ ({z,i,j} : Finset κ), k x := by simp [a,b,n]
      _ ≤ ∑ x, k x := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = 2 := h
  omega

theorem three_sources {κ : Type*} [Fintype κ]
    (x y : κ → Counts (Fin 3)) (m : Counts κ)
    (target : ∀ i, 2 ≤ ∑ l, x l i)
    (budget : ∑ l, m l = 4)
    (fits : ∀ j l, almost (x l) j + y l j ≤ m l) :
    (∃ l, m l = 4 ∧ ∀ i, x l i = 2 ∧ y l i = 0) ∨
    (∃ l u, l ≠ u ∧ m l = 2 ∧ m u = 2 ∧
      ∀ i, x l i = 1 ∧ x u i = 1 ∧ y l i = 0 ∧ y u i = 0) := by
  obtain ⟨k,hk,hm,hxy⟩ := forced_source (by decide) x y m 2 target (by simpa using budget) fits
  norm_num at hm
  rcases two_distribution k hk with ⟨i,p,_⟩ | ⟨i,j,n,p,q,_⟩
  · left
    exact ⟨i,by rw [hm,p],fun w => by simpa [p] using hxy i w⟩
  · right
    refine ⟨i,j,n,by rw [hm,p],by rw [hm,q],?_⟩
    intro w
    have := hxy i w
    have := hxy j w
    omega

end RealCode
end KSFinal
