module

public import LogRank.JetRankRegular
public import LogRank.SampleLevel
public import LogRank.CrossTerms

/-! Uniform input tests and the two prepared lists in their selected dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


def Tail (K : ℕ) (U : Finset Y) (x : Y → H → ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (A : Matrix J H ℝ), Contractive A →
    (∑ i ∈ U, if 4 * Angle.mass A / (Fintype.card H : ℝ) + 1 / (K:ℝ)^64000 < test A (x i)
        then (1 : ℝ) else 0) ≤ (U.card : ℝ) * exp (-(K:ℝ)^60000)

def Bad (K : ℕ) (Q : Matrix Z (H × L) ℝ) (v : H → ℝ) : Prop :=
  ∃ w : L → ℝ, w ⬝ᵥ w = 1 ∧ 1 / (K:ℝ)^2400 < test Q (tens v w)

structure Input (K e : ℕ) (T : Finset Y) (v : Y → H → ℝ)
    (Q : Matrix Z (H × L) ℝ) : Prop where
  nonempty : T.Nonempty
  left : Fintype.card H ≤ K^e
  right : Fintype.card L ≤ K^e
  out : Fintype.card Z ≤ K^e
  short : Contractive Q
  unit : ∀ i ∈ T, v i ⬝ᵥ v i ≤ 1
  tail : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
    (∑ i ∈ T, if 4 / (K:ℝ)^4000 < test Q (tens (v i) w) then (1 : ℝ) else 0)
       ≤ (T.card : ℝ) * exp (-(K:ℝ)^200000)
  bad : (T.card : ℝ) * exp (-(K:ℝ)^6000) ≤
    ∑ i ∈ T, if Bad K Q (v i) then (1 : ℝ) else 0

structure Ready (K e : ℕ) (U : Finset Y) (x : Y → H → ℝ) (y : Y → L → ℝ)
    (z : Y → Z → ℝ) (Q : Matrix Z (H × L) ℝ) (s : ℝ) : Prop where
  nonempty : U.Nonempty
  left : Fintype.card H ≤ K^e
  right : Fintype.card L ≤ K^e
  out : Fintype.card Z ≤ K^e
  short : Contractive Q
  xunit : ∀ i ∈ U, x i ⬝ᵥ x i ≤ 1
  yunit : ∀ i ∈ U, y i ⬝ᵥ y i ≤ 1
  zunit : ∀ i ∈ U, z i ⬝ᵥ z i ≤ 1
  lo : 1 / (K:ℝ)^1202 ≤ s
  signal : ∀ i ∈ U, s ≤ z i ⬝ᵥ (Q *ᵥ tens (x i) (y i))
  mass : Angle.mass Q ≤ (Fintype.card H : ℝ) * Fintype.card L * s^2 / (K:ℝ)^1596
  xtail : Tail K U x
  ytail : Tail K U y

end LogRank.PaneFlow
