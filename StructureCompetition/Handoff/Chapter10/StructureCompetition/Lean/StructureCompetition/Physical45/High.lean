module

public import StructureCompetition.Physical45.Fraction

/-! NIL-PHYSICAL-44. The support cutoff in the monic triangular basis applies to every polynomial of degree below 45. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

variable {a b c τ : ℝ} {p q t : ℝ[X]} {j : ℕ}

lemma entry_high (a b c : ℝ) (hd : p.natDegree < j) : entry a b c j p = 0 := by
  by_cases hj : j < 45
  · by_contra hn
    let u := extract a b c p
    let D := Finset.univ.filter (fun i => u i ≠ 0)
    have hm : (⟨j,hj⟩ : Fin 45) ∈ D := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by rw [entry_fin a b c ⟨j,hj⟩] at hn;exact hn⟩
    let i := D.max' ⟨_,hm⟩
    have le : (⟨j,hj⟩ : Fin 45) ≤ i := D.le_max' _ hm
    have hi : u i ≠ 0 := (Finset.mem_filter.mp (D.max'_mem _)).2
    have eq : frame (quartic a b c) u = readLin p :=
      (changeBasis a b c).apply_symm_apply _
    have zero : frame (quartic a b c) u i = 0 := by
      rw [eq]
      exact coeff_eq_zero_of_natDegree_lt (hd.trans_le (show j ≤ i.val from le))
    rw [frame_apply,Finset.sum_eq_single i] at zero
    · rw [row_diag,mul_one] at zero
      exact hi zero
    · intro k _ hk
      by_cases h : u k = 0
      · rw [h,zero_mul]
      have hi' : k ≤ i := D.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      rw [row_lower a b c (Fin.lt_def.mp (lt_of_le_of_ne hi' hk)),mul_zero]
    simp
  simp [entry,hj]

theorem entries_unique (a b c : ℝ) (hp : p.natDegree < 45) (hq : q.natDegree < 45)
    (h : ∀ i : Fin 45, entry a b c i p = entry a b c i q) : p = q := by
  have he : extract a b c p = extract a b c q := by
    funext i
    simpa only [entry_fin] using h i
  exact (rebuild_extract a b c hp).symm.trans ((congrArg (rebuild (quartic a b c)) he).trans
    (rebuild_extract a b c hq))

lemma top_difference (hp : p.natDegree ≤ 44) (hq : q.natDegree ≤ 44)
    (he : p.coeff 44 = q.coeff 44) (hf : p.coeff 43 = q.coeff 43) :
    (p-q).natDegree ≤ 42 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sub,sub_eq_zero]
  by_cases h : n = 43
  · exact h.symm ▸ hf
  by_cases h' : n = 44
  · exact h'.symm ▸ he
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < n by omega),
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < n by omega)]

end
end StructureCompetition.Physical45
