module
public import RollingFourier.LevelComplete
public import RollingFourier.UniformRetained

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory WeightedSinc
noncomputable section
variable {A : Type}

def actualRetained (h : RevealedHistory A) (hsub : h.retained ⊆ range h.proposals.length) :
    Finset (Fin h.proposals.length) :=
  h.retained.attach.image (fun i : h.retained =>
    (⟨i.val,mem_range.1 (hsub i.property)⟩ : Fin h.proposals.length))

lemma actualRetained_card (h : RevealedHistory A) (hsub : h.retained ⊆ range h.proposals.length) :
    (actualRetained h hsub).card = h.retained.card := by
  unfold actualRetained
  rw [card_image_of_injective _ (fun a b h => Subtype.val_injective (congrArg Fin.val h)),card_attach]

lemma actualRetained_image (h : RevealedHistory A) (hsub : h.retained ⊆ range h.proposals.length) :
    (actualRetained h hsub).image Fin.val = h.retained := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hi
    obtain ⟨k,_,hk⟩ := mem_image.1 hj
    rw [← hk]
    exact k.property
  · intro hi
    refine mem_image.2 ⟨⟨i,mem_range.1 (hsub hi)⟩,?_,rfl⟩
    exact mem_image.2 ⟨⟨i,hi⟩,mem_attach _ _,rfl⟩

theorem filled_history_retained (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (N : ℕ)
    (hW : 0 < W) (hfilled : (revealHistory W allowed coin proposal N).accepted = W) :
    let h := revealHistory W allowed coin proposal N
    ∃ S : Finset (Fin h.proposals.length), S.card = W ∧ 0 < S.card ∧
      h.proposals.length = W+h.rejected ∧ S.image Fin.val = h.retained := by
  set h := revealHistory W allowed coin proposal N
  have H := revealed_retention W allowed coin proposal N
  let S := actualRetained h H.1
  have hcard : S.card=W := (actualRetained_card h H.1).trans (H.2.trans hfilled)
  have hc := card_le_card H.1
  have hle : h.accepted ≤ h.proposals.length := by simpa [H.2] using hc
  refine ⟨S,hcard,hcard.symm ▸ hW,?_,actualRetained_image h H.1⟩
  unfold RevealedHistory.rejected
  omega

def retainedLaw {T : ℕ} (S : Finset (Fin T)) (hp : 0 < S.card) (x : Fin T → ℤ) : Law where
  A := S
  inst := inferInstance
  w := prefixWeight
  x := fun i => x i.val
  nonneg := prefix_nonneg
  total := prefix_total (by simpa using hp)

lemma retainedLaw_phi {T : ℕ} (S : Finset (Fin T)) (hp : 0 < S.card) (x : Fin T → ℤ) (t : ℝ) :
    (retainedLaw S hp x).phi t = WeightedSinc.fourier (retainedWeight S) x t := by
  exact (retained_fourier_uniform S x t).symm

end
end MultiplicationBudget.RollingFourier
