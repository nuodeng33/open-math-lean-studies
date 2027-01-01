module

public import LogRank.StatePickView
public import LogRank.CrossSingular

/-! Spectral potential and the two frames used by the deletion argument. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

variable {H L : Type} [Fintype H] [Fintype L]

def pot (K : ℕ) (A : Matrix H L ℝ) : ℝ :=
  ((Aᵀ * A)^K).trace

def Cuts (T J : Matrix H H ℝ) : Prop :=
  Contractive T ∧ ∀ x, test J x ≤ 2 * (x ⬝ᵥ x - test T x)

structure Good (K : ℕ) (A : Matrix H L ℝ) (m : ℕ) (a : ℝ)
    (U : Matrix H (Fin m) ℝ) (V : Matrix L (Fin m) ℝ) (ρ : ℝ) : Prop where
  count : m ≤ K^3000
  pos : 0 < a
  lo : 1 ≤ (K:ℝ)^1207 * a
  hi : a ≤ 1
  rho : a/2 ≤ ρ
  massU : mass U = 1
  massV : mass V = 1
  opU : opLE U (2 / √(m:ℝ))
  opV : opLE V (2 / √(m:ℝ))
  pair : Aᵀ * U = ρ • V
  opA : opLE A (2 * ρ)
  top : opLE A (2 * a)
  pp : 0 < pot K A
  lower : -((K:ℝ)^2) ≤ log (pot K A)
  upper : log (pot K A) ≤ 0
  left : ∀ T J : Matrix H H ℝ, Cuts T J →
    pot K A * mass (J * U) ≤ 2 * (K:ℝ) * (pot K A - pot K (T * A))
  right : ∀ T J : Matrix L L ℝ, Cuts T J →
    pot K A * mass (J * V) ≤ 8 * (K:ℝ) * (pot K A - pot K (A * Tᵀ))

end LogRank.HalveFlow
