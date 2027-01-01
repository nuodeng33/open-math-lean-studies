import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SkewTop
open Module

abbrev Form (V : Type*) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] V →ₗ[ℚ] ℚ

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def separates (B : Form V) := ∀ x, (∀ y, B x y = 0) → x = 0

structure Skew (B : Form V) : Prop where
  flip : ∀ x y, B x y = - B y x
  left : separates B

theorem diagonal {B : Form V} (h : Skew B) (x : V) : B x x = 0 := by
  linarith only [h.flip x x]

noncomputable def turn (Q : Form V) (J : End ℚ V) : Form V := Q.comp J

theorem quarter (Q : Form V) (J : End ℚ V)
    (hb : separates Q) (hs : ∀ x y, Q x y = Q y x)
    (hi : ∀ x y, Q (J x) (J y) = Q x y)
    (hj : ∀ x, J (J x) = -x) : Skew (turn Q J) := by
  constructor
  · intro x y
    change Q (J x) y = -Q (J y) x
    have hx := hi (J x) y
    rw [hj, map_neg, LinearMap.neg_apply, hs x (J y)] at hx
    exact hx.symm
  · intro x hx
    have ht : J x = 0 := hb _ hx
    have hh := hj x
    rw [ht, map_zero] at hh
    exact neg_eq_zero.mp hh.symm

end SkewTop
