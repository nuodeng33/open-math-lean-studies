import KSFinalThirtyTwo

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]

variable (F : Family K I A)
variable (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y) = L (y*x))
include hL

variable [Invertible (2 : K)]

/-- Equal degrees suffice. No parity or even-cardinality restriction on the space. -/
theorem trace_same_degree (s t : Finset I) (h : s.card = t.card) :
    L ((F.word s).val * (F.word t).val) =
      if s = t then F.factor s.toList * L 1 else 0 := by
  by_cases he : s = t
  · subst t
    rw [ite_eq_left rfl,word,F.letters_square _ s.nodup_toList,map_smul,smul_eq_mul]
  rw [ite_eq_right he]
  have hdiff : ¬ ∀ i, i ∈ label s ↔ i ∈ label t := by
    intro hst
    have hs := Finset.ext hst
    by_cases hp : t.card % 2 = 0 <;> simp [label,h,hp,he] at hs
  obtain ⟨i,hi⟩ := not_forall.mp hdiff
  apply F.trace_odd L hL i
  rw [F.τ_mul, F.word_sign, F.word_sign]
  by_cases hs : i ∈ label s
  · have ht : i ∉ label t := fun ht => hi ⟨fun _ => ht,fun _ => hs⟩
    rw [ite_eq_left hs,ite_eq_right ht,neg_mul]
  · have ht : i ∈ label t := Classical.byContradiction fun ht =>
      hi ⟨fun h => (hs h).elim,fun h => (ht h).elim⟩
    rw [ite_eq_right hs,ite_eq_left ht,mul_neg]

theorem trace_extract_same_degree (s : Finset I) (x : Finset I → K)
    (hn : L 1 ≠ 0) :
    (F.factor s.toList * L 1)⁻¹ *
      L ((F.word s).val * ∑ t : Finset I with t.card = s.card, x t • (F.word t).val) = x s := by
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩ : s ∈ Finset.univ.filter (fun t : Finset I => t.card = s.card)) (by
      intro t ht hne
      rw [mul_smul_comm,map_smul,F.trace_same_degree L hL _ _ (Finset.mem_filter.mp ht).2.symm,
        ite_eq_right hne.symm,smul_zero])]
  rw [mul_smul_comm,map_smul,F.trace_same_degree L hL _ _ rfl,
    ite_eq_left rfl,smul_eq_mul,mul_comm (x s),inv_mul_cancel_left₀ (mul_ne_zero (F.factor_ne _) hn)]

theorem grade_projection (j : ℕ) (x : Finset I → K)
    (hn : L 1 ≠ 0) :
    let p := fun a => ∑ s : Finset I with s.card = j,
      ((F.factor s.toList * L 1)⁻¹ * L ((F.word s).val * a)) • (F.word s).val
    p (∑ s : Finset I with s.card = j, x s • (F.word s).val) =
      ∑ s : Finset I with s.card = j, x s • (F.word s).val := by
  apply Finset.sum_congr rfl
  intro s hs
  rw [← (Finset.mem_filter.mp hs).2, F.trace_extract_same_degree L hL _ x hn]

end Family
end
end KSFinal
