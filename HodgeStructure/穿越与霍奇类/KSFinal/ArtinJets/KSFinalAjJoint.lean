import KSFinalAjBound

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

variable {f : Row K V B} {g : Row K V (Dual K B)}
variable [FiniteDimensional K V] [FiniteDimensional K B]

theorem loss_cap (h : compatible f g) :
    ∃ j≤finrank K V, firstLoss f g≤j ∧ nextLoss f g≤total (finrank K V) j := by
  have hr := both_losses (stage1 f) (stage1 g) (line_dim f).le
    (by simpa only [Subspace.dual_finrank_eq] using (line_dim g).le :
      finrank K B ≤ finrank K (stage1 g)+rank1 g)
  have ht := both_losses (stage2 f) (stage2 g) (clipped f)
    (by simpa only [Subspace.dual_finrank_eq] using clipped g :
      finrank K B ≤ finrank K (stage2 g)+bound (finrank K V) (rank1 g))
  unfold firstLoss nextLoss lost
  rcases collapse h with hl|hl
  · rw [rank_none hl] at hr ht
    refine ⟨_,upper_dim g,?_,?_⟩
    · omega
    rw [total]
    simp only [bound,tsub_zero,zero_add] at ht ⊢
    omega
  rw [rank_none hl] at hr ht
  refine ⟨_,upper_dim f,?_,?_⟩
  · omega
  rw [total]
  simp only [bound,tsub_zero,zero_add] at ht ⊢
  omega

end ArtinJets
end
end KSFinal
