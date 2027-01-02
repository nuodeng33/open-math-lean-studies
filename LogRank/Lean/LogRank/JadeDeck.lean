module

public import LogRank.JadeOrdinary

/-! Keep the original discounted measurements and all independent tests on one and the same pair. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (coefficient regularizer)
open Square.Fast
open Square.Fast.DoubleMark (boost boost_short boost_mass boost_energy)
variable {ρ δ ε θ α R t₀ η : ℝ} {a₀ : ℕ → ℝ} {f : Key Z d → ℝ} {v : Key Z n → ℝ}
    {s : ℕ} {H₀ B₀ : Op Z h}

open Grade.DoubleMark (lowBand_scale squeeze_empty)
open Grade.TraceCap (Scaled missed central_low)
open Grade.BasinCap (band_damping)

open Square.Fast.Brook (bandTime)


structure PriceTest (K d k m : ℕ) (δ α η ξ : ℝ) : Prop where
  power : 1 ≤ m
  big : (2:ℝ)^6400 ≤ α
  room : 2^400*((m:ℝ)+1)^6 ≤ α
  length : ((2*k:ℕ):ℝ) ≤ α^(m+1)
  price : 0 < η
  fee : 0 < ξ
  pay : (4^(2*k)*η)^(2*m-1) ≤ ξ^m
  floor : floorCost K d k δ ≤ η^2

def Deck (K d k : ℕ) (ρ ε δ α L : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (g u : Key I (2*k) → ℝ) (P : Op I (2*k)),
    en g ≤ 1 ∧ Jade.Target P ε u ∧ g (empty I (2*k)) = 0 ∧
    DegreeLE g k ∧ en (dilate (((2*k:ℕ):ℝ)*α) g) ≤ 1 ∧
    L ≤ g ⬝ᵥ u + δ ∧
    (∀ (s : ℕ), 1 ≤ s → s ≤ 2*k → ∀ (N : ℕ) (t η : ℝ),
      t ≤ bandTime (N+1) → 0 < η → 1 ≤ (16:ℝ)^(N+1)*η →
        α^(2*s) * en (read (bandTest u N t) (concat g g) s) ≤
          bandCost K d (2*k) s ρ ε δ η t) ∧
    ∀ m η ξ, PriceTest K d k m δ α η ξ →
      Jade.Input m k α η ξ g P ∧
      ∀ N j, j ≤ N → Jade.Active (2*k) j ε η → Jade.Bounds u g α ξ N j

end LogRank.Fold
