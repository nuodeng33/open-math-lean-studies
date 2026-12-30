import KSFinalDimension

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [AddCommGroup X] [Module K X]
    [DecidableEq I] [Fintype I] [Invertible (2 : K)]


/-- A finite family of commuting involutions admits simultaneous sign
    decomposition, even on an infinite-dimensional space. -/
theorem signs_span (τ : I → Module.End K X) (hsq : ∀ i x, τ i (τ i x) = x)
    (hcomm : ∀ i j x, τ i (τ j x) = τ j (τ i x)) (R : Submodule K X)
    (h : ∀ (s : Finset I) (x : X), (∀ i, τ i x = if i ∈ s then -x else x) → x ∈ R) :
    ∀ x, x ∈ R := by
  classical
  have part (F : Finset I) (x : X)
      (hx : ∀ i ∉ F, τ i x = x ∨ τ i x = -x) : x ∈ R := by
    induction F using Finset.induction_on generalizing x with
    | empty =>
      apply h (Finset.univ.filter fun i => τ i x = -x)
      intro i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      split
      · assumption
      · exact (hx i (by simp)).resolve_right (by assumption)
    | @insert i F _ ih =>
      have hp : x + τ i x ∈ R := by
        apply ih
        intro j hj
        rw [map_add, hcomm j i]
        by_cases hji : j = i
        · subst j
          exact Or.inl (by rw [hsq,add_comm])
        · rcases hx j (by simp [hji,hj]) with h₀|h₀
          · exact Or.inl (by rw [h₀])
          · exact Or.inr (by rw [h₀,map_neg,neg_add])
      have hm : x - τ i x ∈ R := by
        apply ih
        intro j hj
        rw [map_sub, hcomm j i]
        by_cases hji : j = i
        · subst j
          exact Or.inr (by rw [hsq,neg_sub])
        · rcases hx j (by simp [hji,hj]) with h₀|h₀
          · exact Or.inl (by rw [h₀])
          · exact Or.inr (by rw [h₀,map_neg,neg_sub_neg,neg_sub])
      have h2 := R.smul_mem (⅟(2:K)) (R.add_mem hp hm)
      have hh : x + τ i x + (x - τ i x) = (2:K) • x := by rw [two_smul]; abel
      rw [hh,smul_smul,invOf_mul_self,one_smul] at h2
      exact h2
  exact fun x => part Finset.univ x (by simp)

omit [Fintype I] in
private theorem one_sign_zero (τ : I → Module.End K X) (x : Finset I → X)
    (hx : ∀ s i, τ i (x s) = if i ∈ s then -x s else x s)
    (T : Finset (Finset I)) (h : ∑ s ∈ T, x s = 0) (i : I) :
    (∑ s ∈ T with i ∈ s, x s) = 0 ∧ (∑ s ∈ T with i ∉ s, x s) = 0 := by
  let p := ∑ s ∈ T with i ∈ s, x s
  let q := ∑ s ∈ T with i ∉ s, x s
  have hh : p + q = 0 := (Finset.sum_filter_add_sum_filter_not T (fun s => i ∈ s) x).trans h
  have hp : τ i p = -p := by
    dsimp [p]
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s hs => (hx _ _).trans (ite_eq_left (Finset.mem_filter.mp hs).2)
  have hq : τ i q = q := by
    dsimp [q]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s hs => (hx _ _).trans (ite_eq_right (Finset.mem_filter.mp hs).2)
  have hd := congrArg (τ i) hh
  rw [map_add,hp,hq,map_zero] at hd
  have h2 : (2:K) • p = 0 := by
    rw [two_smul]
    exact (congrArg (· + p) (add_right_cancel (hh.trans hd.symm))).trans (neg_add_cancel p)
  have h0 := (smul_eq_zero.mp h2).resolve_left (Invertible.ne_zero _)
  rw [h0,zero_add] at hh
  exact ⟨h0,hh⟩

/-- Distinct simultaneous sign eigenspaces are independent. -/
theorem signs_independent (τ : I → Module.End K X) (x : Finset I → X)
    (hx : ∀ s i, τ i (x s) = if i ∈ s then -x s else x s)
    (h : ∑ s, x s = 0) : ∀ t, x t = 0 := by
  intro t
  let agree (F : Finset I) := Finset.univ.filter fun s : Finset I =>
    ∀ i ∈ F, (i ∈ s ↔ i ∈ t)
  have ha (F : Finset I) : (∑ s ∈ agree F, x s) = 0 := by
    induction F using Finset.induction_on with
    | empty => simpa [agree] using h
    | @insert i F _ ih =>
      obtain ⟨hp,hq⟩ := one_sign_zero τ x hx _ ih i
      by_cases hi : i ∈ t
      · have he : agree (insert i F) = (agree F).filter fun s => i ∈ s := by
          ext s
          simp [agree, hi, and_comm]
        rw [he]
        exact hp
      · have he : agree (insert i F) = (agree F).filter fun s => i ∉ s := by
          ext s
          simp [agree, hi, and_comm]
        rw [he]
        exact hq
  have he : agree Finset.univ = {t} := by
    ext s
    simp only [agree, Finset.mem_filter, Finset.mem_univ, true_implies, true_and,
      Finset.mem_singleton]
    exact ⟨fun he => Finset.ext he, fun he _ => by rw [he]⟩
  have hz := ha Finset.univ
  rw [he,Finset.sum_singleton] at hz
  exact hz
end
end KSFinal
