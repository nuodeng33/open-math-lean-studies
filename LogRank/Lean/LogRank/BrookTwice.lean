module

public import LogRank.BrookTwiceBase

/-! The path through both arguments has a differentiable first derivative. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix
open scoped Classical
variable {I R : Type} [Fintype I] [CommRing R] [Algebra ℝ R] {x : ℝ → I → R}

theorem Twice.tint_W (hx : Twice x) (T : ℝ) (β : I → ℕ) :
    Twice (fun s => tint (fun i => W T (β i) s) (x s)) := by
  obtain ⟨a,c,ha,hc⟩ := hx
  let w := fun s i => W T (β i) s
  let u := fun s i => b (β i) s * w s i
  let v := fun s i =>
    (b (β i) s * (b (β i) s - 2)) * w s i + b (β i) s * u s i
  have hu (t : ℝ) (i : I) : HasDerivAt (fun s => w s i) (u t i) t :=
    hasDerivAt_W T (β i) t
  have hv (t : ℝ) (i : I) : HasDerivAt (fun s => u s i) (v t i) t :=
    (hasDerivAt_b (β i) t).fun_mul (hu t i)
  refine ⟨fun t => tint (u t) (x t) + tint (w t) (a t),
    fun t => (tint (v t) (x t) + tint (u t) (a t)) +
      (tint (u t) (a t) + tint (w t) (c t)),
    fun t => (ha t).tint_of (w := w) (hu t),?_⟩
  exact fun t => ((ha t).tint_of (w := u) (hv t)).add ((hc t).tint_of (w := w) (hu t))

variable [FiniteDimensional ℝ R]

theorem Twice.strand_of (hx : Twice x) (M : Matrix I (I × I) ℝ) (n : ℕ) :
    Twice (fun s => strand M (x s) n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hx.fuse_of ih M

theorem Twice.series_of (hx : Twice x) (M : Matrix I (I × I) ℝ) (d : ℕ) :
    Twice (fun s => series M d (x s)) := by
  unfold series
  apply Twice.sum
  exact fun n => (hx.strand_of M n).scale _

theorem twice_build (M : Matrix I (I × I) ℝ) (d : ℕ) (x : I → R)
    (T : ℝ) (β : I → ℕ) (n : ℕ) :
    Twice (fun s => build M d (fun i => W T (β i) s) x n) := by
  induction n with
  | zero => exact Twice.const _
  | succ n ih => exact ((Twice.const x).sub ((ih.series_of M d).sub ih)).tint_W T β

theorem path_twice (M : Matrix I (I × I) ℝ) (d : ℕ) (x y : I → R) (T : ℝ) (β : I → ℕ) :
    ∃ a : ℝ → I → R, (∀ t, Tangent (fun s => pathArg M d x y (fun i => W T (β i) s))
      (a t) t) ∧ ∀ t, ∃ u, Tangent a u t := by
  have hx := (twice_build M d x T β d).series_of M d
  have hy := (twice_build M d y T β d).series_of M d
  obtain ⟨a,b,ha,hb⟩ := (Twice.const (x+y)).add (hx.fuse_of hy M)
  exact ⟨a,ha,fun t => ⟨b t,hb t⟩⟩

end LogRank.Square.Fast.Brook
