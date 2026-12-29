module

public import LogRank.SlotDualRoots

/-! The bounded probe captures the signal without any density assumption on the signs. -/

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

theorem density_one {A : Matrix X I ℝ} (ha : ∀ i, A i ⬝ᵥ A i = 1)
    {R : Matrix I I ℝ} (hp : R.PosSemidef) (hs : R * R = density A) :
    mass R = 1 := by rw [mass,sym hp,hs,density_trace ha]

theorem payoff (hl : Root (signal a P) L) (hb : Root Q B)
    (hn : Root (signal b₀ Q) N) (hh : Root P H)
    (ha : ∀ i, a i ⬝ᵥ a i = 1) (hg : ∀ j, b₀ j ⬝ᵥ b₀ j = 1)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    {F : X → Y → ℝ} (hΓ : 0 ≤ Γ) (hf : ∀ x y, F x y = Γ * (a x ⬝ᵥ b₀ y)) :
    Γ * (1-(deviation a P + deviation b₀ Q)/2) ≤
      SlotDual.test (batch P) (batch Q) L B H N F := by
  obtain ⟨h₁,he⟩ := pair_left hl hb
  obtain ⟨h₂,hf'⟩ := pair_right hn hh
  have h := (SlotFidelity.powers_stormer h₁ h₂)
  rw [he,hf'] at h
  have hw := h.trans (SlotMix.distance a b₀ hp hq)
  rw [mass_diff,density_one (left_unit ha hp hq) h₁ he,
    density_one (right_unit hg hp hq) h₂ hf',sym h₂] at hw
  rw [SlotDual.test,twist_eq _ hf,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (batch (right b₀ P Q))ᵀ,← transpose_mul,sym h₂]
  exact mul_le_mul_of_nonneg_left (by linarith only [hw]) hΓ

end LogRank.SlotDual
