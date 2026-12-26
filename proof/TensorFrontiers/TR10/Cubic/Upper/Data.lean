module

public import TensorFrontiers.TR10.Cubic.Upper.Span

/-! End-to-end interfaces for the edge-cochain form of the construction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type} [Fintype α] [Fintype κ] [Fintype γ]

/-- All arrays, including all primitive values, are finite.
The last two fields certify the coordinate span of the projected columns. -/
structure Data (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] where
  p : κ → α → ℂ
  c : κ → ℂ
  tag : α → Option γ
  base : κ → α
  f : γ → α → α → ℂ
  b : γ → α → α → ℂ
  θ : α → Vec
  duals : α → Vec
  faces : κ → Fin 4 → α
  corners : γ → Fin 3 → α
  incidence : ∀ u i, p u (faces u i) ≠ 0
  oriented : Oriented θ faces p c
  closed : Cochains p tag base f b
  circuit : cubes c p = 0
  weights : ∀ u, c u ≠ 0
  balanced : Balanced θ p
  dual : Paired θ duals tag
  triples : Triples tag corners
  span_eq : FullKernel θ p

namespace Data

variable (D : Data α κ γ)

def projection := projector D.θ D.duals D.tag
def h := primary D.base D.f
def w := secondary D.base D.f D.b
def A := variation D.projection D.p D.h
def B := variation D.projection D.p D.w
def H := core D.c D.p D.A D.B
def T := Normalize.extend D.H D.p

theorem primitives : Primitives D.p D.tag D.projection D.h D.w :=
  D.closed.tables.primitives D.dual D.balanced

theorem supported : Normalize.Supported D.H D.p :=
  (D.dual.preserves D.triples D.span_eq).supported D.c D.h D.w

theorem upper {n : ℕ} (e : Fin n ≃ α ⊕ κ) :
    Border (encode e D.T) (Fintype.card κ) ∧ Symmetric (encode e D.T) :=
  D.primitives.upper D.circuit D.weights e

theorem symmetry (i j k : α) :
    tri D.c D.A D.p D.p i j k = tri D.c D.A D.p D.p k j i :=
  D.primitives.variation_sym D.circuit i j k

theorem readout {i j k : α} {a e d : γ}
    (hi : D.tag i = some a) (hj : D.tag j = some e) (hk : D.tag k = some d)
    (hae : a ≠ e) (hed : e ≠ d) :
    D.H i j k = ∑ u, D.c u * D.A u i * D.A u j * D.A u k :=
  D.primitives.readout hi hj hk hae hed

theorem entry {i j k : α} {a e d : γ}
    (hi : D.tag i = some a) (hj : D.tag j = some e) (hk : D.tag k = some d)
    (hae : a ≠ e) (hed : e ≠ d) :
    6 * D.H i j k = -(vol (D.duals i) (D.duals j) (D.duals k) *
      edgeCup D.tag D.faces (D.f a) (D.f e) (D.f d)) := by
  rw [← D.closed.cup D.incidence hae d]
  exact D.primitives.mixed_cup D.circuit D.balanced D.oriented hi hj hk hae hed
    (dualRow_projector hi) (dualRow_projector hj) (dualRow_projector hk)

theorem nonzero {i j k : α} {a e d : γ}
    (hi : D.tag i = some a) (hj : D.tag j = some e) (hk : D.tag k = some d)
    (hae : a ≠ e) (hed : e ≠ d)
    (hv : vol (D.duals i) (D.duals j) (D.duals k) ≠ 0)
    (hs : edgeCup D.tag D.faces (D.f a) (D.f e) (D.f d) ≠ 0) :
    D.H i j k ≠ 0 := by
  have he := D.entry hi hj hk hae hed
  intro hz
  rw [hz,mul_zero] at he
  exact neg_ne_zero.mpr (mul_ne_zero hv hs) he.symm

theorem vanish {i j : α} {a e : γ} (hi : D.tag i = some a)
    (hj : D.tag j = some e) (hae : a ≠ e) {t : κ} (ht : D.p t i ≠ 0) :
    D.A t j = 0 := D.primitives.variation_vanish hi hj hae ht

/-- The cyclic sums of primary edge values in oriented order are periods. -/
structure RingAt (a : γ) (i j k : α) where
  ring : Finset κ
  left : κ → α
  right : κ → α
  factor : ℂ
  seam : Seam D.p D.c D.tag D.projection a i j k ring left right factor
  left_tag : ∀ u ∈ ring, D.tag (left u) = none
  right_tag : ∀ u ∈ ring, D.tag (right u) = none
  period : (∑ u ∈ ring, D.f a (right u) (left u)) ≠ 0

theorem ring_square {i j k : α} {a : γ} (hj : D.tag j = some a)
    (r : D.RingAt a i j k) :
    Normalize.squareMap D.p D.c (fun u => D.A u i) j k ≠ 0 := by
  change tri D.c (variation D.projection D.p D.h) D.p D.p i j k ≠ 0
  intro hz
  apply r.period
  rw [← D.closed.tables.seam_eq r.seam r.left_tag r.right_tag]
  exact (D.primitives.period hj r.seam).symm.trans (by rw [hz,mul_zero])

theorem ring_trace {i j k : α} {a : γ} (hj : D.tag j = some a)
    (r : D.RingAt a i j k) :
    (∑ t, D.c t * (D.A t i * D.p t j * D.p t k +
      D.p t i * D.A t j * D.p t k + D.p t i * D.p t j * D.A t k)) ≠ 0 := by
  apply D.primitives.trace_ne D.circuit hj r.seam
  exact (D.closed.tables.seam_eq r.seam r.left_tag r.right_tag).symm ▸ r.period

end Data

end TensorFrontiers.TR10.Cubic.Upper
