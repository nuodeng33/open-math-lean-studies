module

public import StructureCompetition.RealProjection.Boundary

/-! Adding a polynomial to a derivative-closed family by lifting roots and end signs. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

structure Control (B : Finset R[X]) (p : R[X]) (x y : R →+* ℝ) : Prop where
  full : Full B
  contains : derivative p ∈ B
  nonzero : (derivative p).map x ≠ 0
  base : ∀ a, ∃ b, Match B x a y b
  boundary : ∀ a, Boundary B x a → Extends B p x y a
  left : ∀ᶠ t in atBot, Extends B p x y t
  right : ∀ᶠ t in atTop, Extends B p x y t

namespace Control

variable {x y : R →+* ℝ} {B : Finset R[X]} {p : R[X]} {a : ℝ}
variable (h : Control B p x y)
include h

theorem strict {s : ℝ} (ha : 0 < s * value x a p) :
    ∃ t, Match B x a y t ∧ 0 < s * value y t p := by
  obtain ⟨l,hl,hleft⟩ := ((eventually_lt_atBot a).and h.left).exists
  obtain ⟨r,hr,hright⟩ := ((eventually_gt_atTop a).and h.right).exists
  obtain ⟨u,hu,hp,hcase⟩ := witness hl hr h.contains h.nonzero ha
  have e : Extends B p x y u := by
    rcases hcase with hb|rfl|rfl
    · exact h.boundary _ hb
    · exact hleft
    exact hright
  obtain ⟨v,hv,he⟩ := e
  obtain ⟨b,hb⟩ := h.base a
  have hy := hb.transfer hv hu
  have ho : IsOpen {t | 0 < s * value y t p} :=
    isOpen_lt continuous_const (continuous_const.mul (value_continuous y p))
  have hz : 0 < s * value y v p := ((SameSign.refl s).mul he).1.mp hp
  obtain ⟨z,hz',hmatch⟩ := h.full.approach hb hy ho hz
  exact ⟨z,hmatch,hz'⟩

theorem zero (ha : value x a p = 0) : Extends B p x y a := by
  by_cases hn : Boundary B x a
  · exact h.boundary a hn
  obtain ⟨z,hz,hnz⟩ := nearby_strict (by norm_num : (-1:ℝ) ≠ 0) hn h.contains h.nonzero ha
  obtain ⟨w,hw,hnw⟩ := nearby_strict one_ne_zero hn h.contains h.nonzero ha
  obtain ⟨b,hb,hb'⟩ := h.strict hnz
  obtain ⟨c,hc,hc'⟩ := h.strict hnw
  obtain ⟨d,hd,h0⟩ := h.full.cross (p := p) (hz.trans hb) (hw.trans hc)
    (by linarith) (by linarith)
  exact ⟨d,hd,by rw [ha,h0]⟩

theorem lift (a : ℝ) : Extends B p x y a := by
  rcases lt_trichotomy (value x a p) 0 with g|g|g
  · obtain ⟨z,hz,hs⟩ := h.strict (s := -1) (a := a) (by linarith)
    exact ⟨z,hz,SameSign.strict_neg g (by linarith)⟩
  · exact h.zero g
  obtain ⟨z,hz,hs⟩ := h.strict (s := 1) (a := a) (by linarith)
  exact ⟨z,hz,SameSign.strict_pos g (by linarith)⟩

end Control

end

end StructureCompetition.RealProjection
