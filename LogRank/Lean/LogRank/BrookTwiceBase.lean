module

public import LogRank.BrookChartMerge
public import LogRank.BrookDial

/-! Two weak derivatives of finite curves and their products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix
open scoped Classical

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {x y : ℝ → E}

def Twice (x : ℝ → E) : Prop :=
  ∃ u v : ℝ → E, (∀ t, Tangent x (u t) t) ∧ ∀ t, Tangent u (v t) t

theorem Twice.const (x : E) : Twice (fun _ => x) :=
  ⟨fun _ => 0,fun _ => 0,fun _ => Tangent.const _,fun _ => Tangent.const _⟩

theorem Twice.add (hx : Twice x) (hy : Twice y) : Twice (fun s => x s + y s) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  exact ⟨fun t => a t + c t,fun t => b t + d t,fun t => (ha t).add (hc t),
    fun t => (hb t).add (hd t)⟩

theorem Twice.sub (hx : Twice x) (hy : Twice y) : Twice (fun s => x s - y s) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  exact ⟨fun t => a t - c t,fun t => b t - d t,fun t => (ha t).sub (hc t),
    fun t => (hb t).sub (hd t)⟩

theorem Twice.scale (hx : Twice x) (r : ℝ) : Twice (fun s => r • x s) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  exact ⟨fun t => r • a t,fun t => r • b t,fun t => (ha t).scale r,fun t => (hb t).scale r⟩

theorem Twice.sum {J : Type} {f : ℝ → J → E} (S : Finset J)
    (h : ∀ j, Twice (fun s => f s j)) : Twice (fun s => ∑ j ∈ S, f s j) := by
  unfold Twice at h
  choose a b ha hb using h
  exact ⟨fun t => ∑ j ∈ S, a j t,fun t => ∑ j ∈ S, b j t,
    fun t => Tangent.sum (fun j _ => ha j t),fun t => Tangent.sum (fun j _ => hb j t)⟩

end

variable {I R : Type} [Fintype I] [CommRing R] [Algebra ℝ R] {x y : ℝ → I → R}

theorem Twice.fuse_of [FiniteDimensional ℝ R] (hx : Twice x) (hy : Twice y)
    (M : Matrix I (I × I) ℝ) : Twice (fun s => fuse M (x s) (y s)) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  refine ⟨fun t => fuse M (a t) (y t) + fuse M (x t) (c t),
    fun t => (fuse M (b t) (y t) + fuse M (a t) (c t)) +
      (fuse M (a t) (c t) + fuse M (x t) (d t)),fun t => (ha t).fuse_of (hc t) M,?_⟩
  exact fun t => ((hb t).fuse_of (hc t) M).add ((ha t).fuse_of (hd t) M)

end LogRank.Square.Fast.Brook
