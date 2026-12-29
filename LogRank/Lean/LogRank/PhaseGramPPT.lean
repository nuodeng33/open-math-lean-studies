module

public import LogRank.BlockTiltPairs
public import LogRank.PhaseGramKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The sign-conjugated product Gaussian and its partial transpose are both
positive semidefinite at squared scale product at least $(πΓ/2)^2$. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Real
open scoped ComplexOrder

variable {X Y I : Type} [Fintype I]

def direct (f : X → Y → Bool) (m n : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    Matrix (X × Y) (X × Y) ℝ :=
  Matrix.of fun u v =>
    kernel m n a b u v * Paths.signed f u.1 u.2 * Paths.signed f v.1 v.2

def crossed (f : X → Y → Bool) (m n : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    Matrix (X × Y) (X × Y) ℝ :=
  Matrix.of fun u v =>
    kernel m n a b u v * Paths.signed f u.1 v.2 * Paths.signed f v.1 u.2

def partialTranspose (A : Matrix (X × Y) (X × Y) ℝ) :
    Matrix (X × Y) (X × Y) ℝ :=
  Matrix.of fun u v => A (u.1,v.2) (v.1,u.2)

theorem partialTranspose_direct (f : X → Y → Bool) (m n : ℝ)
    (a : X → I → ℝ) (b : Y → I → ℝ) :
    partialTranspose (direct f m n a b) = crossed f m n a b := by
  ext u v
  simp only [partialTranspose, direct, crossed, kernel, Matrix.of_apply]
  rw [dotProduct_comm (b v.2) (b u.2)]

def scale (Γ : ℝ) : ℝ := π * Γ / 2

theorem signed_phase (f : X → Y → Bool) (i x : X) (j y : Y) :
    Complex.exp (↑((π / 2) * (Paths.signed f i y - Paths.signed f x j)) * Complex.I) =
      ↑(Paths.signed f i y * Paths.signed f x j) := by
  cases h : f i y <;> cases g : f x j <;>
    norm_num [Paths.signed, h, g]

theorem crossed_eq_phase {Γ : ℝ} (f : X → Y → Bool) (m n : ℝ)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ) :
    (crossed f m n a b).map Complex.ofReal = phase m n (scale Γ) a b := by
  ext u v
  have he : scale Γ * (a u.1 ⬝ᵥ b v.2 - a v.1 ⬝ᵥ b u.2) =
      (π / 2) * (Paths.signed f u.1 v.2 - Paths.signed f v.1 u.2) := by
    rw [hs, hs]
    unfold scale
    field_simp
  simp only [Matrix.map_apply, crossed, phase, Matrix.of_apply]
  rw [he, signed_phase]
  simp only [Complex.ofReal_mul, mul_assoc]

variable [Fintype X] [Fintype Y]

theorem direct_pos (f : X → Y → Bool) {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (a : X → I → ℝ) (b : Y → I → ℝ) :
    (direct f m n a b).PosSemidef := by
  let v : X × Y → ℝ := fun p => Paths.signed f p.1 p.2
  have hp := (kernel_pos hm hn a b).hadamard (posSemidef_vecMulVec_self_star v)
  convert hp using 1
  ext i j
  simp [direct, v, vecMulVec_apply, mul_assoc]

theorem crossed_pos {Γ m n : ℝ} (f : X → Y → Bool)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : scale Γ ^ 2 ≤ m*n) :
    (crossed f m n a b).PosSemidef := by
  apply real_pos_of_complex
  rw [crossed_eq_phase f m n a b hΓ hs]
  exact phase_pos_of_le hm hn hc a b

theorem ppt {Γ : ℝ} (f : X → Y → Bool)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ) :
    (direct f (scale Γ) (scale Γ) a b).PosSemidef ∧
    (crossed f (scale Γ) (scale Γ) a b).PosSemidef := by
  have hm : 0 ≤ scale Γ := by unfold scale; positivity
  exact ⟨direct_pos f hm hm a b, crossed_pos f a b hΓ hs hm hm (sq _).le⟩

theorem normalized_ppt {Γ : ℝ} (f : X → Y → Bool)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (ha : ∀ i, a i ⬝ᵥ a i = 1) (hb : ∀ y, b y ⬝ᵥ b y = 1)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ) :
    (direct f (scale Γ) (scale Γ) a b).PosSemidef ∧
    (partialTranspose (direct f (scale Γ) (scale Γ) a b)).PosSemidef ∧
    ∀ u, direct f (scale Γ) (scale Γ) a b u u = 1 := by
  rw [partialTranspose_direct]
  obtain ⟨h₁,h₂⟩ := ppt f a b hΓ hs
  refine ⟨h₁, h₂, ?_⟩
  intro u
  cases h : f u.1 u.2 <;> simp [direct, kernel, ha, hb, Paths.signed, h]

end LogRank.PhaseGram
