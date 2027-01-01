import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace Sheet
open Finset Classical

structure Family (I V : Type) [AddCommGroup V] [Module ℚ V] where
  d : ℚ
  e : ℚ
  dpos : 1 < d
  epos : 0 < e
  root : I → V
  eta : V
  pull : I → V
  pair : V →ₗ[ℚ] V →ₗ[ℚ] ℚ
  sym : ∀ x y, pair x y = pair y x
  rr : ∀ i j, pair (root i) (root j) = if i = j then 2 else 0
  rq : ∀ i, pair (root i) eta = 2
  qq : pair eta eta = 2*d
  qt : ∀ i, pair eta (pull i) = 0
  tt : ∀ i j, pair (pull i) (pull j) = e * pair (root i) (pull j)
  more : Set V
  mr : ∀ u ∈ more, ∀ i, pair (root i) u = 0
  mq : ∀ u ∈ more, pair eta u = 0
  mt : ∀ u ∈ more, ∀ i, pair (pull i) u = 0
  hod : Submodule ℚ V
  qh : eta ∈ hod
  th : ∀ i, pull i ∈ hod
  sign : ∀ u ∈ hod, pair u eta = 0 → (∀ i, pair u (pull i) = 0) →
    (∀ w ∈ more, pair u w = 0) → 0 ≤ pair u u ∧ (pair u u = 0 → u = 0)

variable {I V : Type} [AddCommGroup V] [Module ℚ V] (s : Family I V)

def err (i : I) : V :=
  (s.d*s.e) • s.root i - s.e • s.eta - s.d • s.pull i

def gram (i j : I) : ℚ := s.pair (s.root i) (s.pull j)

theorem gram_symm (i j : I) : gram s i j = gram s j i := by
  apply mul_left_cancel₀ (ne_of_gt s.epos)
  rw [gram,gram,← s.tt,← s.tt,s.sym]

theorem err_q (i : I) : s.pair (err s i) s.eta = 0 := by
  have qt : s.pair (s.pull i) s.eta = 0 := (s.sym _ _).trans (s.qt i)
  simp only [err,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,s.rq,s.qq,qt]
  ring

theorem err_t (i j : I) : s.pair (err s i) (s.pull j) = 0 := by
  simp only [err,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,s.tt,s.qt]
  ring

theorem err_more (i : I) {w : V} (hw : w ∈ s.more) : s.pair (err s i) w = 0 := by
  simp only [err,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,s.mr w hw,s.mt w hw,s.mq w hw]
  ring

end Sheet
