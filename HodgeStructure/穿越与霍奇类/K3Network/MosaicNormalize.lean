import MosaicStar
import MosaicColour
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace KSMosaic
open Finset

variable {K : Type} [Field K] [CharZero K]

structure Block (K : Type) (V : Type) [Field K] [AddCommGroup V]
    [Module K V] (n : ℕ) where
  total : V
  action : Fin n → Fin n → V
  sound : ∀ x y, (n : K) • action x y = if x = y then total else 0

variable {V : Type} [AddCommGroup V] [Module K V] {n r d : ℕ}

def leftAtom (U : Roots K r d) (hr : 0 < r) (e : Fin d) (v : V) :
    Block K V n where
  total := v
  action x y := (∑ z : Fin r × Fin n,
       starBack U e x z * starTo U e z y) • v
  sound x y := by
    rw [star_left U hr]
    have nz : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt x.isLt).ne'
    by_cases h : x = y <;> simp [h, smul_smul, nz]

def rightOrbit (U : Roots K r d) (v : V) :
    Block K V (r*n) where
  total := (d : K) • v
  action x y := (∑ e : Fin d, ∑ z : Fin n,
       starTo U e (finProdFinEquiv.symm x) z *
       starBack U e z (finProdFinEquiv.symm y)) • v
  sound x y := by
    simp only [star_right, EmbeddingLike.apply_eq_iff_eq]
    have nz : ((r*n : ℕ) : K) ≠ 0 :=
       Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt x.isLt).ne'
    by_cases he : x = y
    · simp only [he, ↓reduceIte, smul_smul, ← Nat.cast_mul, mul_div_cancel₀ _ nz]
    · simp [he]

def leftColours (a b f : ℕ) (v : V) : Block K V (a*f) where
  total := ((a:K)*b) • v
  action x y := ((f:K)⁻¹ * (∑ i : Fin a, ∑ j : Fin b, ∑ z : Fin b × Fin f,
        tile K i j z (finProdFinEquiv.symm x) *
        tile K i j z (finProdFinEquiv.symm y))) • v
  sound x y := by
    simp only [colours_left, EmbeddingLike.apply_eq_iff_eq]
    have nz : (f:K) ≠ 0 :=
       Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_ne_zero (by
         intro h; have := x.isLt; simp [h] at this)))
    by_cases he : x = y
    · simp only [he, ↓reduceIte, smul_smul, Nat.cast_mul]
      rw [← mul_assoc, mul_inv_cancel_right₀ nz]
    · simp [he]

def rightColours (a b f : ℕ) (v : V) : Block K V (b*f) where
  total := ((a:K)*b) • v
  action x y := ((f:K)⁻¹ * (∑ i : Fin a, ∑ j : Fin b, ∑ z : Fin a × Fin f,
        tile K i j (finProdFinEquiv.symm x) z *
        tile K i j (finProdFinEquiv.symm y) z)) • v
  sound x y := by
    simp only [colours_right, EmbeddingLike.apply_eq_iff_eq]
    have nz : (f:K) ≠ 0 :=
       Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_ne_zero (by
         intro h; have := x.isLt; simp [h] at this)))
    by_cases he : x = y
    · simp only [he, ↓reduceIte, smul_smul, Nat.cast_mul]
      rw [← mul_assoc, mul_inv_cancel_right₀ nz, mul_comm]
    · simp [he]

end KSMosaic
