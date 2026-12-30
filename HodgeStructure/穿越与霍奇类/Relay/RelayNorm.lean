import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module LinearMap
noncomputable section
namespace Relay

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]


structure Form (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  b : V → V → K
  swap : ∀ x y, b x y = b y x
  sep : ∀ x, b x x = 0 → x = 0
  van : ∀ x, b x 0 = 0

def dual (B : Form K V) (G : Form K W)
    (C : V →ₗ[K] W) (D : W →ₗ[K] V) : Prop :=
  ∀ x y, B.b x (D y) = G.b (C x) y

variable {B : Form K V} {G : Form K W} {C : V →ₗ[K] W} {D : W →ₗ[K] V}

theorem normal (adj : dual B G C D) (x y : V) :
    B.b x ((D.comp C) y) = B.b ((D.comp C) x) y := by
  rw [comp_apply,comp_apply,adj,G.swap,← adj,B.swap]

theorem seen (adj : dual B G C D) {x : V} (h : C x ≠ 0) :
    B.b x ((D.comp C) x) ≠ 0 := by
  rw [comp_apply,adj]
  exact fun hz => h (G.sep _ hz)

end Relay
end
