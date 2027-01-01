import AxesBlock

namespace KSAxes
open Matrix
variable {K I : Type} [Field K] [CharZero K]

theorem detSquareAux (n : ℕ) :
    ∀ (I : Type) [Fintype I] [DecidableEq I] (_ : Fintype.card I = n)
        (A : Matrix I I K), Aᵀ = -A → ∃ x : K, A.det = x ^ 2 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I _ _ hi A ha
    rcases isEmpty_or_nonempty I with hI|hI
    · exact ⟨1, by rw [Matrix.det_isEmpty, one_pow]⟩
    by_cases hf : A = 0
    · exact ⟨0, by rw [hf, Matrix.det_zero, sq, zero_mul]⟩
    obtain ⟨i,j,h⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra! hh
      apply hf
      exact Matrix.ext hh
    have hij : i ≠ j := by
      intro he
      rw [he] at h
      exact h (diagZero A ha j)
    let f : Fin 2 → I := fun u => if u = 0 then i else j
    have hf' : Function.Injective f := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [f,hij,hij.symm]
    let J := {a : I // ¬a ∈ Set.range f}
    let e : Fin 2 ⊕ J ≃ I :=
      (Equiv.sumCongr (Equiv.ofInjective f hf') (Equiv.refl J)).trans
        (Equiv.sumCompl (fun a => a ∈ Set.range f))
    have hj : Fintype.card J < n := by
      have hc := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_fin, hi] at hc
      omega
    let M := A.submatrix e e
    have hm (a b : Fin 2 ⊕ J) : M b a = -M a b :=
      congrArg (fun D => D (e a) (e b)) ha
    have hu : M.toBlocks₁₁ᵀ = -M.toBlocks₁₁ :=
      Matrix.ext (fun a b => hm (.inl a) (.inl b))
    have hv : M.toBlocks₂₂ᵀ = -M.toBlocks₂₂ :=
      Matrix.ext (fun a b => hm (.inr a) (.inr b))
    have hb : M.toBlocks₂₁ = -M.toBlocks₁₂ᵀ :=
      Matrix.ext (fun a b => hm (.inl b) (.inr a))
    have he : M.toBlocks₁₁ 0 1 ≠ 0 := h
    let _ : Invertible M.toBlocks₁₁ :=
      M.toBlocks₁₁.invertibleOfIsUnitDet (by rw [firstSquare _ hu]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ he))
    obtain ⟨y,hy⟩ := ih _ hj J rfl _ (pivot _ M.toBlocks₁₂ _ hu hv)
    refine ⟨M.toBlocks₁₁ 0 1 * y, ?_⟩
    rw [← Matrix.det_submatrix_equiv_self e A]
    change M.det = _
    nth_rw 1 [← M.fromBlocks_toBlocks]
    rw [hb, Matrix.det_fromBlocks₁₁, firstSquare _ hu, hy, mul_pow]

end KSAxes
