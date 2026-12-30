import KSFinalDimension

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [Invertible (2 : K)]
  [DecidableEq I] {U : Subalgebra K A}

def vanishes (U : Subalgebra K A) (a d : Finset I → A) (T : Finset (Finset I)) : Prop :=
  ∀ x : U, (∑ s ∈ T, a s * x.val * d s) = 0

variable {a d : Finset I → A} {T : Finset (Finset I)}

theorem separate_one (i : I) (g : U) (hg : IsUnit g.val)
    (hd : ∀ s, g.val * d s = if i ∈ s then -(d s * g.val) else d s * g.val)
    (h : vanishes U a d T) :
    vanishes U a d (T.filter fun s => i ∈ s) ∧
    vanishes U a d (T.filter fun s => i ∉ s) := by
  have hsep (x : U) :
      (∑ s ∈ T with i ∈ s, a s * x.val * d s) = 0 ∧
      (∑ s ∈ T with i ∉ s, a s * x.val * d s) = 0 := by
    let f (s : Finset I) := a s * x.val * d s
    let p := ∑ s ∈ T with i ∈ s, f s
    let q := ∑ s ∈ T with i ∉ s, f s
    have hsum : p + q = 0 :=
      (Finset.sum_filter_add_sum_filter_not T (fun s => i ∈ s) f).trans (h x)
    have hdiff : -p + q = 0 := by
      apply hg.mul_right_cancel
      rw [zero_mul, ← h (x*g), add_mul, neg_mul]
      rw [← Finset.sum_filter_add_sum_filter_not T (fun s => i ∈ s)]
      dsimp [p,q,f]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro s hs
        simp only [mul_assoc, hd s,
            ite_eq_left (Finset.mem_filter.mp hs).2, mul_neg]
      · apply Finset.sum_congr rfl
        intro s hs
        simp only [mul_assoc, hd s,
            ite_eq_right (Finset.mem_filter.mp hs).2]
    have hpp : p = -p := add_right_cancel (hsum.trans hdiff.symm)
    have h2 : (2 : K) • p = 0 := by
      rw [two_smul]
      exact (congrArg (· + p) hpp).trans (neg_add_cancel p)
    have hp := (smul_eq_zero.mp h2).resolve_left (Invertible.ne_zero _)
    rw [hp,zero_add] at hsum
    exact ⟨hp,hsum⟩
  exact ⟨fun x => (hsep x).1, fun x => (hsep x).2⟩

/-- A finite family of right factors is linearly distinguishable, even allowing
    arbitrary ambient left coefficients, if one can test each sign independently. -/
theorem separate_all [Fintype I] (g : I → U) (hg : ∀ i, IsUnit (g i).val)
    (hd : ∀ i s, (g i).val * d s = if i ∈ s then -(d s * (g i).val) else d s * (g i).val)
    (hu : ∀ s, IsUnit (d s)) (h : vanishes U a d Finset.univ) :
    ∀ s, a s = 0 := by
  intro t
  let agree (F : Finset I) := Finset.univ.filter fun s : Finset I =>
    ∀ i ∈ F, (i ∈ s ↔ i ∈ t)
  have ha (F : Finset I) : vanishes U a d (agree F) := by
    induction F using Finset.induction_on with
    | empty => simpa [agree] using h
    | @insert i F _ ih =>
      obtain ⟨hp,hq⟩ := separate_one i (g i) (hg i) (hd i) ih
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
  apply (hu t).mul_right_cancel
  have hzero := ha Finset.univ 1
  rw [he] at hzero
  simpa using hzero

end
end KSFinal
