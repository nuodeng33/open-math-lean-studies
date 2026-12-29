import PairsSelect

noncomputable section
namespace RootBudget
variable {K : Type} [Field K] {s : Polynomial K} {n m k r : ℕ}
variable {ι : Type} [Fintype ι]
open Polynomial Finset

variable {B : Type} {S : B → Word ι → Prop}

def FitsWith (S : B → Word ι → Prop) (r : ℕ) := ∃ T : Finset B, T.card ≤ r ∧ Covers S T

omit [Fintype ι] in
theorem noEmptyCover (h : FitsWith S r) : 1 ≤ r := by
  obtain ⟨T,hT,ht⟩ := h
  obtain ⟨b,hb,_⟩ := ht (fun _ => false)
  exact (card_pos.mpr ⟨b,hb⟩).trans_le hT

omit [Fintype ι] in
theorem byOne (h : ∃ b, ∀ w, S b w) (hr : 1 ≤ r) : FitsWith S r := by
  obtain ⟨b,hb⟩ := h
  exact ⟨{b},by rwa [card_singleton],fun w => ⟨b,mem_singleton_self _,hb w⟩⟩

variable [NeZero (2:K)]

theorem even_iff (hs : IsRootJet (2*m) s) (hm : 0 < m)
    (hu : upperData (2*m) s m k S) :
    FitsWith S r ↔ 1 ≤ r :=
  ⟨noEmptyCover,byOne (coverEven hs hm hu)⟩

theorem odd_iff (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hl : lowerData (2*m+1) s m k S) (hu : upperData (2*m+1) s m k S)
    (hk : k ≤ Fintype.card ι) :
    FitsWith S r ↔ 2^(Fintype.card ι - k) ≤ r := by
  constructor
  · rintro ⟨T,hT,ht⟩
    exact (coverLower hs hm hl hk ht).trans hT
  · intro h
    obtain ⟨T,hT,ht⟩ := coverUpper hs hm hu hk
    exact ⟨T,hT.trans h,ht⟩

theorem sameQuota {s₀ : K[X]} (hs₀ : IsRootJet (2*m) s₀)
    (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hk : k ≤ Fintype.card ι) :
    (FitsWith (box (2*m) s₀ m k ι) r ↔ 1 ≤ r) ∧
    (FitsWith (box (2*m+1) s m k ι) r ↔ 2^(Fintype.card ι-k) ≤ r) :=
  ⟨even_iff hs₀ hm (actual _ _ _ _).2,
    odd_iff hs hm (actual _ _ _ _).1 (actual _ _ _ _).2 hk⟩

theorem allTwentyOne (K : Type) [Field K] [NeZero (2:K)] (hm : 0 < m) (r : ℕ) :
    ∃ s₀ s : K[X], IsRootJet (2*m) s₀ ∧ IsRootJet (2*m+1) s ∧
    (FitsWith (box (2*m) s₀ m 0 (Fin 21)) r ↔ 1 ≤ r) ∧
    (FitsWith (box (2*m+1) s m 0 (Fin 21)) r ↔ 2097152 ≤ r) := by
  obtain ⟨s₀,h₀⟩ := rootJetExists K (2*m)
  obtain ⟨s,hs⟩ := rootJetExists K (2*m+1)
  refine ⟨s₀,s,h₀,hs,?_⟩
  simpa only [Fintype.card_fin,Nat.sub_zero,show (2:ℕ)^21 = 2097152 by decide] using
    sameQuota (ι := Fin 21) (k:=0) (r:=r) h₀ hs hm (Nat.zero_le _)


end RootBudget
