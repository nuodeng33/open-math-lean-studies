import KSFinalNorm

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


namespace Family

variable [Invertible (2 : K)]
abbrev Mat32 (K : Type*) := Matrix (Fin 32) (Fin 32) K

/-- Thirty-two real or rational coordinates, eight Clifford axes, four
    multiplicity operators. One trace-dual pair of bases works for every input. -/
theorem thirty_two (G : Family K (Fin 8) (Mat32 K)) :
    ∃ (b : Module.Basis (Fin 4) K G.Z) (w : Fin 4 → G.Z),
      ∀ x : Mat32 K, (∑ s : Finset (Fin 8), ∑ j : Fin 4,
        ((((-1 : K)^(s.card*(s.card-1)/2) * ∏ i ∈ s, G.ν i)⁻¹) *
          Matrix.trace ((G.word s).val * (x * (w j).val))) •
          ((G.word s).val * (b j).val)) = x := by
  let b := Module.finBasisOfFinrankEq K G.Z G.rank_eight
  obtain ⟨w,hw⟩ := G.matrix_recovery (by decide) b
  refine ⟨b,w,fun x => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl ?_) (hw x)
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  rw [G.inverse_word,G.factor_val,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]

end Family
end
end KSFinal
