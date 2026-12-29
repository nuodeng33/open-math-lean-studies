import PairsClosed

noncomputable section
namespace RootBudget
open Polynomial Finset
variable {L d n m k r : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Polynomial ℂ} {p q u v : ℕ → Polynomial ℂ}

def quantity (ι : Type) [Fintype ι] [DecidableEq ι]
    (n m k r count : ℕ) (s : ℂ[X]) (w : ℝ) : Prop :=
  (FitsWith (permitted (ι:=ι) n m k s) r ↔ count ≤ r) ∧
    Preserved (permitted (ι:=ι) n m k s) r w

theorem optimal (hm : 0 < m) (hr : 1 ≤ r) (hk : k ≤ Fintype.card ι) :
    ∃ s₀ s : ℂ[X], IsRootJet (2*m) s₀ ∧ IsRootJet (2*m+1) s ∧
        quantity ι (2*m) m k r 1 s₀ 0 ∧
        quantity ι (2*m+1) m k r (2^(Fintype.card ι-k)) s
          (width (2^(Fintype.card ι-k)) r) := by
  obtain ⟨s₀,h₀⟩ := rootJetExists ℂ (2*m)
  obtain ⟨s₁,h₁⟩ := rootJetExists ℂ (2*m+1)
  have hm₀ : 1 ≤ 2*m := by omega
  have hm₁ : 1 ≤ 2*m+1 := by omega
  let := nonemptyParameter (2*m) m k ι hm₀
  let := nonemptyParameter (2*m+1) m k ι hm₁
  refine ⟨s₀,s₁,h₀,h₁,⟨?_,?_⟩,?_,?_⟩
  · exact even_iff h₀ hm (upperClosedModel hm₀)
  · exact intrinsicEven closedAccept hr h₀ hm (upperClosedModel hm₀)
  · exact odd_iff h₁ hm lowerClosedModel (upperClosedModel hm₁) hk
  · exact intrinsicOdd closedAccept hr h₁ hm lowerClosedModel (upperClosedModel hm₁) hk

theorem orbit (hm : 0 < m) (hr : 1 ≤ r) :
    ∃ s₀ s : ℂ[X], IsRootJet (2*m) s₀ ∧ IsRootJet (2*m+1) s ∧
       quantity (Fin 21) (2*m) m 0 r 1 s₀ 0 ∧
       quantity (Fin 21) (2*m+1) m 0 r 2097152 s (width 2097152 r) := by
  simpa only [Fintype.card_fin,Nat.sub_zero,show (2:ℕ)^21 = 2097152 by decide] using
    optimal (ι := Fin 21) (k:=0) hm hr (Nat.zero_le _)


end RootBudget
