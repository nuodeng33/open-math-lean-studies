import FixedGapWords

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {α β ι : Type*}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

variable {G : Matrix α α K} {H : Matrix β β K} {N : ℕ}
  {J : Matrix α ι K} {E : Matrix ι α K} {l : K} {Z : Matrix α α K}

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] [DecidableEq ι] [Fintype ι] in
theorem gram_symm (hg : Gᵀ = G) :
    (Jᵀ*G*J)ᵀ = Jᵀ*G*J := by
  rw [transpose_mul,transpose_mul,transpose_transpose,hg,Matrix.mul_assoc]

theorem spectral_rank (arith : FinitePoints K N) (hg : Gᵀ = G)
    (dg : 0 < (Jᵀ*G*J).det) (hl : 0 < l) (S : Space J E Z l)
    {R : Set K} (many : R.Infinite)
    (pos : ∀ t ∈ R, 0 < l*(4 * t^(2*N)-l))
    (p : ∀ t ∈ R, ∃ P : Pair G H (t^(2*N)), diff P = Z) :
    4 ∣ Fintype.card ι := by
  refine multiple_four arith (gram_symm hg) dg hl many pos ?_
  intro t ht
  obtain ⟨P,hp⟩ := p t ht
  exact eigendata P (show Space J E (diff P) l from hp.symm ▸ S)

end FixedGap
