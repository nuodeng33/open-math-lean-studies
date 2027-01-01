import FixedGapSmall

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reduction [Nonempty ι] {A : Matrix ι ι K} (h : Aᵀ = -A) (hd : A.det ≠ 0) :
    ∃ (r : ℕ) (C : Matrix (Fin r) (Fin r) K) (a : K),
      Cᵀ = -C ∧ Fintype.card ι = 2 + r ∧ A.det = a ^ 2 * C.det := by
  classical
  have he : ∃ i j, A i j ≠ 0 := by
    by_contra! ht
    have hA : A = 0 := Matrix.ext ht
    exact hd (by rw [hA,det_zero])
  obtain ⟨i,j,hij⟩ := he
  obtain ⟨e,hin,h0,h1⟩ := pivot h hij
  let Q := fun x => x ∈ Set.range e
  let Z := {x // ¬Q x}
  let r := Fintype.card Z
  let f : (Fin 2 ⊕ Fin r) ≃ ι := (Equiv.sumCongr (Equiv.ofInjective e hin)
    (Fintype.equivFin Z).symm).trans (Equiv.sumCompl Q)
  have hf : ∀ i : Fin 2, f (Sum.inl i) = e i := fun _ => rfl
  let B := A.submatrix f f
  have ht : Bᵀ = -B := by unfold B; rw [transpose_submatrix,h]; rfl
  have hn : B.toBlocks₁₁ 0 1 ≠ 0 := by
    change A (f (.inl 0)) (f (.inl 1)) ≠ 0
    rwa [hf,hf,h0,h1]
  obtain ⟨C,hC,detC⟩ := drop_pair ht hn
  refine ⟨r,C,B.toBlocks₁₁ 0 1,hC,?_,?_⟩
  · rw [← Fintype.card_congr f, Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  · exact (det_submatrix_equiv_self f A).symm.trans detC

end FixedGap
