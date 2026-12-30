module

public import LogRank.BasinBlock

/-! Common hypotheses for a sequence of nested low-output estimates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {h : ℕ}

structure WindowBounds (A : BranchMap I h) (τ a b g : I → ℝ)
    (d : ℕ) (L : ℝ) : Prop where
  degree : 0 < d
  length : 1 ≤ h
  fits : h ≤ d
  scale : 0 < L
  cost : Cost A (64^h)
  output : ∀ i, |a i| ≤ 1
  base : ∀ i, 0 ≤ b i
  upper : ∀ i, b i ≤ 2
  weight : ∀ i, 0 ≤ g i
  tape : ∀ i, (τ i)^2 ≤ rate d L
  turn : ∀ {s : ℝ} {k : ℕ}, 1 ≤ s → 0 < k → (k:ℝ) ≤ (s^2)^16 →
    Cost (Exchange.turn (screened A (below (s^2) g a)
      (heavy k b (fun i => √(b i))))) (64^h*2*((k:ℝ)⁻¹)^2)

def costUnit (h d : ℕ) (L S : ℝ) (g : I → ℝ) (Y : FieldOf I) (H : I → FieldOf I) :=
  fee L S h * √(sqMean d Y + load d g Y) * √(vsq d H)

def lowPair (A : BranchMap I h) (τ a b g : I → ℝ) (d : ℕ)
    (Y : FieldOf I) (H : I → FieldOf I) (s : ℝ) :=
  bracket d Y (contractWord
    (branch A τ (below (s^2) g a) (fun i => √(b i))) H)

end Fire
end LogRank.Square.Fast.Brook
