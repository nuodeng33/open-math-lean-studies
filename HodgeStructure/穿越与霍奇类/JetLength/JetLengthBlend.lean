import JetLengthRows

namespace JetLength

open Finset
variable {K B I J : Type} [Field K] [DecidableEq I]

def blend (f g : Faces B I K) : Faces B I K :=
  fun b S => ∑ T ∈ S.powerset, f b T * g b (S \ T)

theorem vacuum_blend (g : Faces B I K) : blend vacuum g = g := by
  ext b S
  simp [blend,vacuum]

theorem singleton_layer (f g : Faces B I K) (w : B → I → K)
    (h : ∀ b i, f b {i} = w b i) (b : B) (S : Finset I) :
    ∑ T ∈ S.powersetCard 1, f b T * g b (S \ T) = step w g b S := by
  rw [powersetCard_one, sum_map]
  simp [h,sdiff_singleton_eq_erase,step]

theorem only_singletons (f g : Faces B I K) (w : B → I → K)
    (hz : ∀ b, f b ∅ = 0) (h : ∀ b i, f b {i} = w b i)
    {d : ℕ} (hg : Starts d g) (b : B) (S : Finset I) (hs : S.card ≤ d+1) :
    blend f g b S = step w g b S := by
  rw [← singleton_layer f g w h]
  apply Eq.symm
  apply sum_subset
  · intro T ht
    exact mem_powerset.mpr (mem_powersetCard.mp ht).1
  intro T ht hn
  have hsub := mem_powerset.mp ht
  have hc := card_sdiff_add_card_eq_card hsub
  have hne : T.card ≠ 1 := fun he => hn (mem_powersetCard.mpr ⟨hsub,he⟩)
  by_cases h0 : T.card = 0
  · rw [card_eq_zero.mp h0,hz,zero_mul]
  rw [hg b (S \ T) (by omega), mul_zero]

end JetLength
