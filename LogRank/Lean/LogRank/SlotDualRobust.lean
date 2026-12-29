module

public import LogRank.SlotDualPayoff
public import LogRank.SlotDualPolar

/-! The lower bound survives real responses varying arbitrarily inside every queried letter class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t ε Γ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]
  {a : X → D → ℝ} {b₀ : Y → D → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
  {L : Matrix (D × I) X ℝ} {H : Matrix I X ℝ}
  {N : Matrix (D × J) Y ℝ} {B : Matrix J Y ℝ}
open SlotMix
variable [Nonempty X] [Nonempty Y]

theorem robust (ha : ∀ i, a i ⬝ᵥ a i = 1) (hg : ∀ j, b₀ j ⬝ᵥ b₀ j = 1)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    {F G : X → Y → ℝ} (hΓ : 0 ≤ Γ) (hf : ∀ x y, F x y = Γ * (a x ⬝ᵥ b₀ y))
    (ht : 0 ≤ t) (hz : Lift G P Q t) (he : 0 ≤ ε) (hd : ∀ x y, |F x y-G x y| ≤ ε) :
    Γ * (1-(deviation a P + deviation b₀ Q)/2) ≤
      t + ε * √(Fintype.card D:ℝ) := by
  obtain ⟨L,hl⟩ := chooseRoot (signal a P)
  obtain ⟨B,hb⟩ := chooseRoot Q
  obtain ⟨N,hn⟩ := chooseRoot (signal b₀ Q)
  obtain ⟨H,hh⟩ := chooseRoot P
  apply (payoff hl hb hn hh ha hg hp hq hΓ hf).trans
  have hu := perturb (mass_one hp) (mass_one hq) hl.polar hh.polar hb.polar hn.polar he hd
  have hw : SlotDual.test (batch P) (batch Q) L B H N G ≤ t :=
    (SlotFidelity.trace_compress _ (combine hl.polar hb.polar)
      (SwapDual.flip (turn hh.polar hn.polar))).trans (affordable hz ht)
  linarith only [hu,hw]

end LogRank.SlotDual
