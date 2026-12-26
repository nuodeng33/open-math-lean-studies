module

public import TensorFrontiers.TR10.Cubic.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Intrinsic hypotheses for recovering the projective labels of a cubic limit.
The flattening need only contain the specified rank-size minor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

/-- Rank, reduced point locus, unique relation, and exclusion from the cubic
span. No bound on an approximation rate is part of the hypotheses. -/
structure Rigid (T : Cube ι) (p : κ → ι → ℂ) (c : κ → ℂ) : Prop where
  full : ∃ (row : κ → ι) (col : κ → ι × ι),
    (Matrix.of fun i j => T (row i) (col j).1 (col j).2).det ≠ 0
  nonzero : ∀ k, p k ≠ 0
  points : ∀ v : ι → ℂ, v ≠ 0 →
    (fun i j => v i * v j) ∈ Submodule.span ℂ (Set.range T) →
      ∃ k, ∃ a : ℂ, v = a • p k
  tangent : ∀ k (v : ι → ℂ),
    (fun i j => p k i * v j + v i * p k j) ∈ Submodule.span ℂ (Set.range T) →
      ∃ a : ℂ, v = a • p k
  unique : ∀ w : κ → ℂ, cubes w p = 0 → ∃ a : ℂ, w = a • c
  outside : ∀ w : κ → ℂ, cubes w p ≠ T

namespace Normalize

def sq (v : ι → ℂ) : ι → ι → ℂ := fun i j => v i * v j

def sample (row : κ → ι) (col : κ → ι × ι) (T : Cube ι) : Matrix κ κ ℂ :=
  Matrix.of fun i j => T (row i) (col j).1 (col j).2

variable {n : ℕ}

def decode (e : Fin n ≃ ι) (S : Tensor 3 n) : Cube ι :=
  fun i j k => S ![e.symm i, e.symm j, e.symm k]

theorem encode_decode (e : Fin n ≃ ι) (T : Cube ι) :
    decode e (encode e T) = T := by
  funext i j k
  simp [decode, encode]

theorem decode_cont (e : Fin n ≃ ι) : Continuous (decode e) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

omit [Fintype κ] [DecidableEq κ] in
def coeffOf (a : κ ≃ Fin n) {m : ℕ} (P : Powers m n) : κ → ℂ :=
  P.1 ∘ a

omit [Fintype κ] [DecidableEq κ] in
def columnOf (e : Fin n ≃ ι) {m : ℕ} (a : κ ≃ Fin m) (P : Powers n m) :
    κ → ι → ℂ :=
  fun j i => P.2 (a j) (e.symm i)

omit [DecidableEq κ] in
theorem decode_powers (e : Fin n ≃ ι) {m : ℕ} (a : κ ≃ Fin m) (P : Powers n m) :
    decode e (powers 3 P) = cubes (coeffOf a P) (columnOf e a P) := by
  funext i j k
  unfold decode powers cubes tri
  rw [← Equiv.sum_comp a]
  simp [Fin.prod_univ_succ, coeffOf, columnOf, mul_assoc]

omit [DecidableEq κ] in
theorem initial (e : Fin n ≃ ι) (T : Cube ι)
    (hb : SymBorder (encode e T) (Fintype.card κ)) :
    ∃ (w : ℕ → κ → ℂ) (q : ℕ → κ → ι → ℂ),
      Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T) := by
  obtain ⟨P, hp⟩ := (symBorder_iff _ _).mp hb
  let a := Fintype.equivFin κ
  refine ⟨fun s => coeffOf a (P s), fun s => columnOf e a (P s), ?_⟩
  have he := ((decode_cont e).tendsto _).comp hp
  rw [encode_decode] at he
  exact he.congr' (Eventually.of_forall fun s => decode_powers e a (P s))

end Normalize
end TensorFrontiers.TR10.Cubic
