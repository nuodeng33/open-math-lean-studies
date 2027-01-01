module

public import LogRank.FacetFlowLevel
public import LogRank.PaneFlowBase
public import LogRank.HalveFlowBase

/-! Two current contractions, their inverse transposes and the remaining pressure. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open HalveFlow PaneFlow

structure Pair (H L : Type) [Fintype H] [Fintype L] where
  C : Matrix H H ℝ
  D : Matrix L L ℝ
  W : Matrix H H ℝ
  R : Matrix L L ℝ
  hc : Contractive C
  hd : Contractive D
  hw : Cᵀ * W = 1
  hr : Dᵀ * R = 1

namespace Pair

def initial : Pair H L where
  C := 1
  D := 1
  W := 1
  R := 1
  hc := by intro v; rw [test,one_mulVec]
  hd := by intro v; rw [test,one_mulVec]
  hw := by rw [transpose_one,Matrix.one_mul]
  hr := by rw [transpose_one,Matrix.one_mul]

def act (p : Pair H L) (F : Matrix Z (H × L) ℝ) (z : Z → ℝ) : Matrix H L ℝ :=
  p.C * board F z * p.Dᵀ

def fuel (p : Pair H L) (K : ℕ) (F : Matrix Z (H × L) ℝ) (z : Z → ℝ) : ℝ :=
  (K:ℝ)^2 + log (pot K (p.act F z))

def live (K : ℕ) (F : Matrix Z (H × L) ℝ) (x : Y → H → ℝ) (y : Y → L → ℝ)
    (z : Y → Z → ℝ) (U : Finset Y) (p : Pair H L) : Prop :=
  ∀ i ∈ U, 0 ≤ p.fuel K F (z i) ∧
    test p.W (x i) + p.fuel K F (z i) / (K:ℝ)^2 ≤ 2 ∧
    test p.R (y i) + p.fuel K F (z i) / (K:ℝ)^2 ≤ 2

variable {p : Pair H L}

theorem live.bound (h : live K F x y z V p) {i : Y} (hi : i ∈ V) :
    test p.W (x i) ≤ 2 ∧ test p.R (y i) ≤ 2 := by
  have hpos := div_nonneg (h i hi).1 (sq_nonneg (K:ℝ))
  exact ⟨(le_add_of_nonneg_right hpos).trans (h i hi).2.1,
    (le_add_of_nonneg_right hpos).trans (h i hi).2.2⟩

end Pair

def selectOK (K : ℕ) (A : Matrix H L ℝ) : Prop :=
  ∃ j l : Fin K, ∃ M N r, Good K A (2^j.val) (((2:ℝ)^l.val)⁻¹) M N r

structure Job (K : ℕ) (s : ℝ) (x : Y → H → ℝ) (y : Y → L → ℝ)
    (z : Y → Z → ℝ) (U : Finset Y) (F : Matrix Z (H × L) ℝ) : Prop where
  hk : 10^10 ≤ K
  hf : Contractive F
  lo : 1 / (K:ℝ)^1202 ≤ s
  unit : ∀ i ∈ U, z i ⬝ᵥ z i ≤ 1
  signed : ∀ i ∈ U, s/2 ≤ z i ⬝ᵥ F *ᵥ tens (x i) (y i)
  choose : ∀ A : Matrix H L ℝ, Angle.mass A ≤ 1 →
    ¬ opLE A (((K:ℝ)^1206)⁻¹) → selectOK K A

theorem Job.real (h : Job K s x y z U F) : 100 ≤ (K:ℝ) := by
  have := h.hk
  exact_mod_cast (show 100 ≤ K by omega)

end LogRank.FacetFlow
