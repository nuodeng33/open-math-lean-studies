import KSFinalRlRecover

namespace KSFinal
noncomputable section
namespace RamifiedLoss
open RamifiedJet RamifiedPattern SpectralMenu StructureCompetition SupportChoice
open scoped Classical

variable {K : Type} [Field K] {q n e i m N H W B r k : ℕ}
variable {l : Bits n m W → K} {β : Fin m → K} {M : Costs n m W}

abbrev Offers (n : ℕ) := Fin n → ℕ → ℕ → Prop

/-- The two geometric comparison statements are hypotheses.
Neither a support table nor any entry of the requested matrix
occurs in them. A charge is an upper bound on the number of removed blocks. -/
structure Comparison (l : Bits n m W → K) (β : Fin m → K) (N H r B : ℕ) (code : K)
    (F : Offers n) : Prop where
  descend : ∀ i e c, 0 < e → e ≤ 2*m → c ≤ B+2*W → F i e c →
    ∃ P, Survives l β N r ((2*m)*H) code e i P ∧ B+2*P.card ≤ c
  fill : ∀ i e P, 0 < e → e ≤ 2*m → Survives l β N r ((2*m)*H) code e i P →
    F i e (B+2*P.card)

def Charge (l : Bits n m W → K) (β : Fin m → K) (N H r B : ℕ) (code : K) : Offers n :=
  fun i e c => ∃ P, Survives l β N r ((2*m)*H) code e i P ∧ c = B+2*P.card

theorem paid (l : Bits n m W → K) (β : Fin m → K) (N H r B : ℕ) (code : K) :
    Comparison l β N H r B code (Charge l β N H r B code) := by
  constructor
  · rintro _ _ _ _ _ _ ⟨P,hp,rfl⟩
    exact ⟨P,hp,le_rfl⟩
  · exact fun _ _ P _ _ hp => ⟨P,hp,rfl⟩

def Minimum (F : Offers n) (i : Fin n) (e c : ℕ) : Prop :=
  F i e c ∧ ∀ c', F i e c' → c ≤ c'

def OpenAt (F : Offers n) (B W e : ℕ) (i : Fin n) : Prop :=
  ∃ c ≤ B+2*W, F i e c

theorem exact_price (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Bits n m W) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) {F : Offers n} (hF : Comparison l β N H r B (l (encode M)) F)
    (i : Fin n) (j : Fin m) :
    Minimum F i (period j) (B + 2 * (M i j).val) := by
  have he : 0 < period j := by unfold period; omega
  have hu : period j ≤ 2*m := by unfold period; omega
  constructor
  · rw [← count]
    exact hF.fill i _ _ he hu
      (take_shared hl ht β M _ i j (free _ _ _) (Finset.Subset.refl _))
  · intro c hc
    by_cases h : c ≤ B+2*W
    · obtain ⟨P,hp,hv⟩ := hF.descend i _ c he hu h hc
      have hs := Finset.card_le_card (recover_at hl hβ ht hn hH hp)
      rw [count] at hs
      omega
    · have := (M i j).isLt
      omega

end RamifiedLoss
end
end KSFinal
