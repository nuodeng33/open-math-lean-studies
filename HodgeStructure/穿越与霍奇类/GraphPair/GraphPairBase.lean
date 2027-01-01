import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] V →ₗ[ℚ] ℚ

def both (q : Form V) : Form (V × V) :=
  LinearMap.mk₂ ℚ (fun x y => q x.1 y.1 + q x.2 y.2)
    (by intros; simp [map_add]; ring)
    (by intros; simp [map_smul]; ring)
    (by intros; simp [map_add]; ring)
    (by intros; simp [map_smul]; ring)

theorem both_eq (q : Form V) (x y : V × V) :
    both q x y = q x.1 y.1 + q x.2 y.2 := rfl

def Skew (q : Form V) (A : Module.End ℚ V) : Prop :=
  ∀ x y, q (A x) y = -q x (A y)

def Square (A : Module.End ℚ V) (a : ℚ) : Prop :=
  ∀ x, A (A x) = (-a) • x

def Sim (q : Form V) (B : Module.End ℚ V) (r : ℚ) : Prop :=
  ∀ x y, q (B x) (B y) = r * q x y

end GraphPair
