import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! Punctured skeleta of a relative finite realization. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set

structure Collapse481 {X : Type} [TopologicalSpace X] (U A : Set X) where
  H : C(unitInterval × ↥U, X)
  stay : ∀ t x, H (t,x) ∈ U
  start : ∀ x, H (0,x) = x.val
  finish : ∀ x, H (1,x) ∈ A
  fixed : ∀ t (x : U), x.val ∈ A → H (t,x) = x.val

structure Layer481 {X : Type} [TopologicalSpace X] (k : ℕ) (A B T : Set X) : Prop where
  finite : T.Finite
  below : A ⊆ B \ T
  points : T ⊆ B
  charts : ∀ x : B, x.val ∈ T →
    ∃ e : OpenPartialHomeomorph (↥B) (Fin k → ℝ), x ∈ e.source
  collapse : Nonempty (Collapse481 (B \ T) A)

structure Filtration481 {X : Type} [TopologicalSpace X] (D : Set X) (n : ℕ)
    (Y T : ℕ → Set X) : Prop where
  bottom : Y 0 = D
  top : Y (n+1) = univ
  step : ∀ k, k ≤ n → Layer481 k (Y k) (Y (k+1)) (T k)

end MultiplicationBudget.DropUnion.Twisted481
