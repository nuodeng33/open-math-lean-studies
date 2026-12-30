module

public import LogRank.BrookPlugSpeed

/-! The functional can be changed independently of the polynomial chart. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


def dualDisplay (d : ℕ) (x : I → R) (c : R) : (R →ₗ[ℝ] ℝ) →ₗ[ℝ] FieldOf I where
  toFun L := showAt d L x c
  map_add' L K := by
    apply (showAt_within ..).real_ext ((showAt_within d L x c).add (showAt_within ..))
    intro g
    simp only [showAt_real,Pi.add_apply,LinearMap.add_apply,Complex.ofReal_add]
  map_smul' r L := by
    apply (showAt_within ..).real_ext ((showAt_within d L x c).smul_real r)
    intro g
    simp only [showAt_real,Pi.smul_apply,LinearMap.smul_apply,Complex.real_smul,
      smul_eq_mul,Complex.ofReal_mul]

@[simp] theorem dualDisplay_apply (d : ℕ) (x : I → R) (c : R) (L : R →ₗ[ℝ] ℝ) :
    dualDisplay d x c L = showAt d L x c := rfl

@[simp] theorem showAt_zero_test (d : ℕ) (x : I → R) (c : R) :
    showAt d 0 x c = 0 := map_zero (dualDisplay d x c)

theorem showAt_scale_test (d : ℕ) (x : I → R) (c : R) (L : R →ₗ[ℝ] ℝ) (r : ℝ) :
    showAt d (r • L) x c = (r:ℂ) • showAt d L x c := map_smul (dualDisplay d x c) r L

theorem showAt_sub_test (d : ℕ) (x : I → R) (c : R) (L K : R →ₗ[ℝ] ℝ) :
    showAt d (L-K) x c = showAt d L x c - showAt d K x c :=
  map_sub (dualDisplay d x c) L K

theorem Tangent.read {e : ℝ → R →ₗ[ℝ] ℝ} {v : R →ₗ[ℝ] ℝ} (he : Tangent e v t)
    (d : ℕ) (x : I → R) (c : R) :
    Tangent (fun s => showAt d (e s) x c) (showAt d v x c) t :=
  he.map (dualDisplay d x c)

theorem Tangent.fixed_word {e : ℝ → R →ₗ[ℝ] ℝ} {v : R →ₗ[ℝ] ℝ} (he : Tangent e v t)
    (hx : Deep P 1 x) (hp : P^(d+1) = ⊥) (p : Tape I n) :
    Tangent (fun s => wordPart p (showAt d (e s) x 1))
      (wordPart p (showAt d v x 1)) t := by
  simp only [wordPart_showAt hx hp]
  exact he.read _ _ _

end LogRank.Square.Fast.Brook
