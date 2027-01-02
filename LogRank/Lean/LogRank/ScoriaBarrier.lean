module

public import LogRank.ScoriaExcess

/-! Every possible switching time fails at one common excess peak. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

variable {ν q : ℝ}

def Controlled {Z I : Type} [Fintype Z] [Fintype I] {k : ℕ}
    (u : Coef Z (k+k)) (B : Matrix (Key Z (k+k)) I ℝ) (κ₀ κ₁ α : ℝ)
    (N : ℕ) (f : Coef Z (k+k)) (c t q ν : ℝ) : Prop :=
  let d := k+k
  let β := labels u B κ₀ κ₁ N
  let M := driverMatrix u B
  let D := letters (Q u) (AxisFlow.axes B)
  let H := √(rawAmount u B κ₀ κ₁ α N f c t)/16
  Corona.Costs M (radius d α) (bandTime (N+1)) β D f t q (Corona.trim Z d)
    ν (ν*H) H (ν*H)

theorem error_small {x H ν : ℝ} (hh : 0 ≤ H) (hν : 0 < ν) (h₀ : 0 ≤ x)
    (hx : √x ≤ ν*(√H/16)/ν + √H/16 + ν*(√H/16)/ν) : x ≤ H/6 := by
  rw [mul_div_cancel_left₀ _ hν.ne'] at hx
  have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  rw [Real.sq_sqrt h₀] at hm
  nlinarith only [hm,hh,Real.sq_sqrt hh]

variable {u f : Coef Z (k+k)} {B : Matrix (Key Z (k+k)) I ℝ}

theorem Excess.fails (he : Excess u B κ₀ κ₁ α N f φ c t X)
    (hf : DegreeLE f k) (hk : 0 < k+k) (ha : 1 ≤ α) (hν : 0 < ν)
    (ht : t ≤ q) (hq : q ≤ bandTime (N+1)) :
    ¬ Controlled u B κ₀ κ₁ α N f c t q ν := by
  intro hC
  have hH : 0 ≤ rawAmount u B κ₀ κ₁ α N f c t := sqMean_nn _
  have hq₀ : 0 ≤ ν * (√(rawAmount u B κ₀ κ₁ α N f c t) / 16) := by positivity
  have huv : Q u * (Q u)ᵀ = 1 := AxisFlow.axes_left_of (kernel u)
  have hp : radius (k+k) α ≠ 0 := by unfold radius; positivity
  apply he.defect.not_ge
  exact error_small hH hν (sqMean_nn _)
    (Corona.error_bound hf hk huv (AxisFlow.axes_left_of B) hp (labels u B κ₀ κ₁ N)
      hν hq₀ hq₀ ht hq hC)

end LogRank.Scoria
