module

public import TensorFrontiers.TR10.Cubic.Local.Trace

/-! A finite certificate excludes the full symmetric degeneration, with no bound on its order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

open scoped Matrix

variable [DecidableEq ι] [DecidableEq κ]

/-- One marked coordinate, its first variation and its ordinary neighbors. -/
structure Mark (p : κ → ι → ℂ) (c : κ → ℂ) where
  i : ι
  A : κ → ℂ
  C : Chart p c i A
  regular : ∀ l ∈ C.B, Nonempty (Chart p c l 0)

/-- The coefficient read at three separated marked coordinates. -/
structure Readout (T : Cube ι) (g h l : Mark p c) : Prop where
  gh : Apart g.C h.C
  gl : Apart g.C l.C
  hl : Apart h.C l.C
  value : T g.i h.i l.i = form c g.A h.A l.A
  nonzero : T g.i h.i l.i ≠ 0

/-- Compare the three corners of a missing triangle against the same
two distant coordinates. -/
structure Certificate (T : Cube ι) (p : κ → ι → ℂ) (c : κ → ℂ) where
  a : Mark p c
  b : Mark p c
  d : Mark p c
  h : Mark p c
  l : Mark p c
  no_face : ∀ t, p t a.i = 0 ∨ p t b.i = 0 ∨ p t d.i = 0
  period : Trace p c a.i b.i d.i a.A b.A d.A ≠ 0
  first : Readout T a h l
  second : Readout T b h l
  third : Readout T d h l

variable [IsDomain R] {s : Run σ T p c} {g h l : Mark p c}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem Run.cyclic (s : Run σ T p c) (i j k : ι) : T i j k = T j k i := by
  have h := form_cycle s.w (fun t => s.P t i) (fun t => s.P t j) (fun t => s.P t k)
  rw [s.eqn,s.eqn] at h
  rw [← s.redZ,← s.redZ,mul_left_cancel₀ s.nz h]

theorem Readout.drift (hr : Readout T g h l)
    (X : Center s g.C) {Y : Center s h.C} {Z : Center s l.C}
    (b : Active Y) (d : Active Z) :
    Drift s g.i g.A X.f (b.d * d.d) := by
  let a := Classical.choice (mixed_forces hr.gh.left.disj hr.gl.left.disj
    hr.hl.left.disj hr.nonzero X Y Z)
  apply a.drift
  rw [← mul_assoc]
  exact mixed_product (Classical.choice (neighbors s g.C g.regular))
    (Classical.choice (neighbors s h.C h.regular))
    (Classical.choice (neighbors s l.C l.regular))
    hr.gh hr.gl hr.hl a b d hr.value hr.nonzero

theorem Certificate.no_run (H : Certificate T p c) (s : Run σ T p c) : False := by
  let X := Classical.choice (center_exists s H.a.C)
  let W := Classical.choice (center_exists s H.b.C)
  let V := Classical.choice (center_exists s H.d.C)
  let Y := Classical.choice (center_exists s H.h.C)
  let Z := Classical.choice (center_exists s H.l.C)
  have h1 : T H.h.i H.l.i H.a.i ≠ 0 := by rw [← s.cyclic];exact H.first.nonzero
  have h2 : T H.l.i H.a.i H.h.i ≠ 0 := by rw [← s.cyclic];exact h1
  let b := Classical.choice (mixed_forces H.first.hl.left.disj H.first.gh.right.disj
    H.first.gl.right.disj h1 Y Z X)
  let d := Classical.choice (mixed_forces H.first.gl.right.disj H.first.hl.right.disj
    H.first.gh.left.disj h2 Z X Y)
  have he : σ.res (b.d * d.d) = 0 := by rw [map_mul,b.van,zero_mul]
  exact H.period (trace_zero he X.row W.row V.row (H.first.drift X b d)
    (H.second.drift W b d) (H.third.drift V b d) H.no_face)

theorem Certificate.no_escape (H : Certificate T p c) : ¬ Nonempty (Escape T p c) :=
  fun a => H.no_run (runOfEscape (Classical.choice a))

end TensorFrontiers.TR10.Cubic.Local
