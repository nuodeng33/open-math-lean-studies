module

public import LogRank.SpectrumScores
public import LogRank.SpectrumFlips

/-! The altered Boolean table may be computed by any deterministic protocol, using any number of alternating messages. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {S A' : Finset X} {T D : Finset Y}

theorem changed_depth (hc : Core f s c S T) (hs : A' ⊆ S) (ht : D ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*D.card)
    (g : ↥A' → ↥D → Bool) (he : s*changes (block f A' D) g ≤ b*(A'.card*D.card)) :
    c < q+price (detCommComplexity g) b := by
  by_contra! hn
  obtain ⟨P,hg,hP⟩ := computes_min g
  have hp (w : Bool) : LogRank.Positive.Cost (Signal.yes g w) ((2:ℝ)^detCommComplexity g) := by
    rw [← hg] at hP ⊢
    exact (Signal.leaf_cost P w).mono (pow_le_pow_right₀ (by norm_num) hP)
  have hh := bound_scores hc hs ht hx hy hn hp
  have h' := give_credit (f := block f A' D) (g := g) (b := b) (s := s)
    (by rwa [Fintype.card_coe,Fintype.card_coe])
  rw [Fintype.card_coe,Fintype.card_coe] at h'
  exact hh.not_ge h'

def Costly (f : X → Y → Bool) (s c : ℕ) :=
  ∀ (g : X → Y → Bool) (b : ℕ), s*changes f g ≤ b*(Fintype.card X*Fintype.card Y) →
    c < price (detCommComplexity g) b

theorem costly (hc : Core f s c S T) (hs : A' ⊆ S) (ht : D ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*D.card) (hq : q < c) :
    Costly (block f A' D) s (c-q) := by
  intro g b he
  rw [Fintype.card_coe,Fintype.card_coe] at he
  have hh := changed_depth hc hs ht hx hy g he
  omega

end LogRank.Spectrum
