import FixedGapBlock

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem descent (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (h : Aᵀ = -A) (hd : A.det ≠ 0) : Even n ∧ IsSquare A.det := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨⟨0,rfl⟩,by rw [det_isEmpty]; exact IsSquare.one⟩
    | succ m =>
      obtain ⟨r,C,a,hC,hr,hD⟩ := reduction h hd
      rw [Fintype.card_fin] at hr
      have nz : C.det ≠ 0 := fun h0 => hd (by rw [hD,h0,mul_zero])
      obtain ⟨ev,sq⟩ := ih r (by omega) C hC nz
      exact ⟨hr.symm ▸ Even.add (by decide : Even 2) ev,hD.symm ▸ (IsSquare.sq a).mul sq⟩

theorem square_even {A : Matrix ι ι K} (h : Aᵀ = -A) (hd : A.det ≠ 0) :
    Even (Fintype.card ι) ∧ IsSquare A.det := by
  let f := (Fintype.equivFin ι).symm
  have hs : (A.submatrix f f)ᵀ = -(A.submatrix f f) := by rw [transpose_submatrix,h]; rfl
  have he := det_submatrix_equiv_self f A
  have both := descent _ _ hs (by rwa [he])
  rwa [he] at both

end FixedGap
