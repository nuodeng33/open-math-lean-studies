import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace HalfSquare

variable {V : Type*} [AddCommGroup V]

structure Form (V : Type*) [AddCommGroup V] where
  q : V → ℤ
  b : V →ₗ[ℤ] V →ₗ[ℤ] ℤ
  polar : ∀ x y, q (x+y) = q x + q y + b x y
  times : ∀ (c : ℤ) x, q (c • x) = c^2 * q x

variable (L : Form V)

lemma Form.symm (x y : V) : L.b x y = L.b y x := by
  have h := L.polar x y
  rw [add_comm x y,L.polar] at h
  omega

lemma Form.zero : L.q 0 = 0 := by
  simpa using L.times 0 0

abbrev Ext (V : Type*) := ℤ × V

def square (v : Ext V) := L.q v.2 - v.1^2

def pairing (v w : Ext V) := L.b v.2 w.2 - 2*v.1*w.1

def marked (D : Ext V) : Prop :=
  square L D = -1 ∧ D.1 % 2 = 1 ∧ ∃ u, D.2 = (2 : ℤ) • u

/-- Eight times the coefficient, so the input is integral. -/
def reading (D W : Ext V) : ℤ :=
  4 * W.1 * (D.1 - W.1) + square L W * (D.1^2 - 1)

/-- The only realization assumption comes from the support formula. -/
def Supports (U : Submodule ℤ ℤ) : Prop :=
  ∀ D W, marked L D → pairing L D W = 0 →
    ∀ k, 8*k = reading L D W → k ∈ U

def flag (h : ℤ) (u : V) : Ext V := (h, (2 : ℤ) • u)

def edge (h : ℤ) (u w : V) : Ext V := (L.b u w, h • w)

lemma make_flag (u : V) (h : ℤ) (he : h^2 = 1 + 4*L.q u) (ho : h % 2 = 1) :
    marked L (flag h u) := by
  refine ⟨?_,ho,u,rfl⟩
  simp only [square,flag,L.times,he]
  ring

lemma make_edge (h : ℤ) (u w : V) :
    pairing L (flag h u) (edge L h u w) = 0 := by
  simp only [pairing,flag,edge,map_smul,LinearMap.smul_apply, smul_eq_mul]
  ring

lemma read_edge (h : ℤ) (u w : V) :
    reading L (flag h u) (edge L h u w) =
      4 * L.b u w * (h - L.b u w) +
      (h^2 * L.q w - (L.b u w)^2) * (h^2 - 1) := by
  simp only [reading,edge,square,flag,L.times]

variable {L} {U : Submodule ℤ ℤ}

theorem Supports.value (s : Supports L U) (u w : V) (h k : ℤ)
    (he : h^2 = 1 + 4*L.q u) (ho : h % 2 = 1)
    (hk : 8*k = 4 * L.b u w * (h - L.b u w) +
      (h^2 * L.q w - (L.b u w)^2) * (h^2 - 1)) : k ∈ U :=
  s _ _ (make_flag L u h he ho) (make_edge L h u w) k ((read_edge L h u w) ▸ hk)

end HalfSquare
