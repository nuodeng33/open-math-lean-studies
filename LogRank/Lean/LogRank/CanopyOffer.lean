module

public import LogRank.CanopyBase
public import LogRank.RankDesignChart
public import LogRank.BlendFactors

/-! A sign factorization with unit vectors or shorter, on any nonempty subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}

structure Fit (f : X → Y → Bool) (U : Finset X) (T : Finset Y) (c : ℝ)
    (x : X → H → ℝ) (y : Y → H → ℝ) : Prop where
  row : U.Nonempty
  col : T.Nonempty
  pos : 0 < c
  left : ∀ i ∈ U, en (x i) ≤ 1
  right : ∀ j ∈ T, en (y j) ≤ 1
  value : ∀ i ∈ U, ∀ j ∈ T, x i ⬝ᵥ y j = c * Paths.signed f i j

theorem Fit.abs (h : Fit f U T c x y) {i j} (hi : i ∈ U) (hj : j ∈ T) :
    |x i ⬝ᵥ y j| = c := by
  rw [h.value _ hi _ hj,abs_mul,abs_of_pos h.pos]
  cases hh : f i j <;> simp [Paths.signed,hh]

theorem Fit.one (h : Fit f U T c x y) : c ≤ 1 := by
  obtain ⟨i,hi⟩ := h.row
  obtain ⟨j,hj⟩ := h.col
  have hh := (Angle.cs (x i) (y j)).trans (mul_le_mul (h.left i hi) (h.right j hj)
    (Angle.nn _) zero_le_one)
  rw [← sq_abs,h.abs hi hj] at hh
  nlinarith

theorem Fit.swap (h : Fit f U T c x y) : Fit (fun j i => f i j) T U c y x :=
  ⟨h.col,h.row,h.pos,h.right,h.left,fun _ hj _ hi =>
    (dotProduct_comm _ _).trans (h.value _ hi _ hj)⟩

def score (L c : ℝ) (U : Finset X) (T : Finset Y) : ℝ :=
  L * log c + log U.card + log T.card

def Stable (f : X → Y → Bool) (L c : ℝ) (U : Finset X) (T : Finset Y) : Prop :=
  ∀ {J : Type} [Fintype J] {V : Finset X} {W : Finset Y} {d : ℝ}
    {x' : X → J → ℝ} {y' : Y → J → ℝ}, Fit f V W d x' y' →
      score L d V W ≤ score L c U T + 1

theorem Stable.swap (h : Stable f L c U T) : Stable (fun j i => f i j) L c T U := by
  intro J _ W V d y' x' h'
  have he := h h'.swap
  unfold score at *
  linarith only [he]

end LogRank.Canopy
