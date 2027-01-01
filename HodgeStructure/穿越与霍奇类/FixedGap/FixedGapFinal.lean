import FixedGapAssemble

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {α β ι : Type*}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

variable {G : Matrix α α K} {H : Matrix β β K} {N : ℕ}
  {J : Matrix α ι K} {E : Matrix ι α K} {l : K} {Z : Matrix α α K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem fixed_diff {r : K} (P : Pair G H r) (L : Matrix α α K) (inv : L*G=1) :
    diff P = L*((P.B-P.C)ᵀ*H)*(P.B-P.C) := by
  unfold diff
  rw [transpose_sub,Matrix.sub_mul P.Bᵀ P.Cᵀ H,P.ba,P.ca,← Matrix.mul_sub,← Matrix.mul_assoc,inv,
    Matrix.one_mul]

theorem fixed_gap (arith : FinitePoints K N) (hg : Gᵀ = G)
    (dg : 0 < (Jᵀ*G*J).det) (hl : 0 < l)
    (L : Matrix α α K) (inv : L*G=1) (D : Matrix β α K)
    (S : Space J E (L*(Dᵀ*H)*D) l) {R : Set K} (many : R.Infinite)
    (pos : ∀ t ∈ R, 0 < l*(4 * t^(2*N)-l))
    (p : ∀ t ∈ R, ∃ P : Pair G H (t^(2*N)), P.B-P.C = D) :
    4 ∣ Fintype.card ι := by
  refine spectral_rank (H := H) arith hg dg hl S many pos ?_
  intro t ht
  obtain ⟨P,hp⟩ := p t ht
  exact ⟨P,by rw [fixed_diff P L inv,hp]⟩

end FixedGap
