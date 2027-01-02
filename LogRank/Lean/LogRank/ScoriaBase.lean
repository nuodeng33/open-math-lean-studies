module

public import LogRank.CoronaPhysical
public import LogRank.Kelvin
public import LogRank.Auriga

/-! The physical slab selected on the table supplies a heat estimate with a single common scale requirement. -/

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

def labels (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ : ℝ) (N : ℕ) :=
  Iris.schedule (kernel u) B κ₀ κ₁ N

def driverMatrix (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) :=
  Iris.product (Q u) (AxisFlow.axes B)

def signal (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ α : ℝ)
    (N : ℕ) (f : Coef Z h) (t : ℝ) :=
  Virga.path B κ₀ κ₁ N u t α f

def radius (h : ℕ) (α : ℝ) := √(h:ℝ)*α

structure Scale (h m : ℕ) (α c η : ℝ) : Prop where
  pos : 1 ≤ h
  deg : h ≤ 2^m
  base : 1 ≤ α
  err : 0 < η
  small : η ≤ 1/8
  size : 2^40*((m:ℝ)+2) ≤ η*α
  heat : 0 ≤ c
  upper : c ≤ 1/100

theorem Scale.positive (hs : Scale h m α c η) : 0 < radius h α := by
  have := hs.pos
  have := hs.base
  unfold radius
  positivity

theorem route (hs : Scale h m α c η) (hu : central u)
    (hb : Helio.Rotation B (Brook.product Z h)) (h₀ : 0 < κ₀) (h₁ : 0 < κ₁)
    (hm : κ₀^2 * Angle.mass (kernel u) ≤ 1) (hn : κ₁^2 * Angle.mass B ≤ 1)
    (N : ℕ) :
    Schedule (driverMatrix u B) h m (radius h α) (bandTime (N+1))
      (labels u B κ₀ κ₁ N) η := by
  intro t ht
  have hz : 2^40*((m:ℝ)+2) * √(h:ℝ) ≤ η * radius h α := by
    rw [radius,mul_left_comm η,mul_comm (2^40*((m:ℝ)+2))]
    exact mul_le_mul_of_nonneg_left hs.size (by positivity)
  exact Auriga.common_run (Helio.kernel_rotation hu) hb h₀ h₁ hm hn ht.2 hs.pos hs.deg
    hs.positive hs.err (hs.small.trans (by norm_num)) hz

end LogRank.Scoria
