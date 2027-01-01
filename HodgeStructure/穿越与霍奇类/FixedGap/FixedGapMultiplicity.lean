import FixedGapArithmetic

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finite_exception {G : Matrix ι ι K} {l : K} {N : ℕ}
    (arith : FinitePoints K N) (hg : Gᵀ = G) (dg : 0 < G.det)
    (hl : 0 < l) (bad : ¬ 4 ∣ Fintype.card ι) :
    Set.Finite {t : K | 0 < l*(4 * t^(2*N)-l) ∧ Nonempty (Spectrum G l (t^(2*N)))} := by
  have nz : (4 : K) ≠ 0 := by norm_num
  apply (arith (4*G.det*l) (l/4) (mul_ne_zero (mul_ne_zero nz dg.ne') hl.ne')
    (div_ne_zero hl.ne' nz)).subset
  rintro t ⟨h,⟨B⟩⟩
  exact parameter (factor hg dg h B bad)

theorem multiple_four {G : Matrix ι ι K} {l : K} {N : ℕ}
    (arith : FinitePoints K N) (hg : Gᵀ = G) (dg : 0 < G.det)
    (hl : 0 < l) {S : Set K} (many : S.Infinite)
    (pos : ∀ t ∈ S, 0 < l*(4 * t^(2*N)-l))
    (data : ∀ t ∈ S, Nonempty (Spectrum G l (t^(2*N)))) : 4 ∣ Fintype.card ι := by
  by_contra bad
  apply many
  exact (finite_exception arith hg dg hl bad).subset (fun t ht => ⟨pos t ht,data t ht⟩)

end FixedGap
