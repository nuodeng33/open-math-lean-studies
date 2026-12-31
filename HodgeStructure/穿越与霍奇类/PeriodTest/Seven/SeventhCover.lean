import SeventhTable

/-! A homogeneous covering bound for the 43 variables. -/
namespace Seventh
open Finset
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {x : ι → ℕ}

omit [Fintype ι] in
theorem pure (b : ι → Fin 4) (i : ι) (h : 7 ≤ x i) :
    ∃ u, table b u ∧ ∀ j, u j ≤ x j := by
  refine ⟨spike i 7, Or.inl ⟨i,rfl⟩,?_⟩
  intro j
  by_cases e : j = i
  · simpa [spike,e] using h
  · simp [spike,e]

omit [Fintype ι] in
theorem pair (b : ι → Fin 4) {i j : ι} (hne : i ≠ j) (hi : 4 ≤ x i) (hj : 3 ≤ x j) :
    ∃ u, table b u ∧ ∀ t, u t ≤ x t := by
  refine ⟨_,Or.inr (Or.inl ⟨i,j,hne,rfl⟩),?_⟩
  intro t
  by_cases ei : t = i
  · simpa [spike,ei,hne] using hi
  by_cases ej : t = j
  · simpa [spike,ej,Ne.symm hne] using hj
  · simp [spike,ei,ej]

omit [LinearOrder ι] in
theorem manyThree (N : Fintype.card ι = 43) (h : 95 ≤ wt x)
    (lo : ∀ i, x i < 4) : 8 < (univ.filter fun i ↦ 3 ≤ x i).card := by
  have h1 (i : ι) : x i ≤ 2 + if 3 ≤ x i then 1 else 0 := by
    specialize lo i
    split <;> omega
  have hs := Finset.sum_le_sum (s := univ) (fun i _ ↦ h1 i)
  unfold wt at h
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, N] at hs
  rw [Finset.card_filter]
  simp at hs
  omega

theorem cover (N : Fintype.card ι = 43) (b : ι → Fin 4) (h : 95 ≤ wt x) :
    ∃ u, table b u ∧ ∀ t, u t ≤ x t := by
  by_cases lo : ∀ i, x i < 4
  · obtain ⟨i,hi,j,hj,k,hk,hij,hjk,hbi,hbj⟩ := grouped _ b (manyThree N h lo)
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    have h3 := (Finset.mem_filter.mp hk).2
    have hik := lt_trans hij hjk
    refine ⟨_,Or.inr (Or.inr ⟨i,j,k,hij,hjk,hbi,hbj,rfl⟩),?_⟩
    intro t
    by_cases ei : t = i
    · simpa [spike,ei,hij.ne,hik.ne] using h1
    by_cases ej : t = j
    · simp [spike,ej,Ne.symm hij.ne,hjk.ne]
      omega
    by_cases ek : t = k
    · simp [spike,ek,Ne.symm hik.ne,Ne.symm hjk.ne]
      omega
    · simp [spike,ei,ej,ek]
  obtain ⟨i,hi⟩ := Classical.not_forall.mp lo
  by_cases hh : 7 ≤ x i
  · exact pure b i hh
  by_cases hj : ∃ j, i ≠ j ∧ 3 ≤ x j
  · obtain ⟨j,hne,hj⟩ := hj
    exact pair b hne (by omega) hj
  have h2 (t : ι) : x t ≤ 2 + spike i 4 t := by
    by_cases et : t = i
    · subst t
      simp [spike]
      omega
    have ht : ¬3 ≤ x t := fun e ↦ hj ⟨t, Ne.symm et,e⟩
    simp [spike,et]
    omega
  have hs := Finset.sum_le_sum (s := univ) (fun t _ ↦ h2 t)
  unfold wt at h
  simp [Finset.sum_add_distrib,N,spike] at hs
  omega

end Seventh
