module

public import StructureCompetition.SignedGluing.OpenWindow

/-!
# Smooth recovery of the entire prefix

FIVE-JOINT.md §1. The representative is recovered on a full open
set of coefficients. Smoothness is recorded separately for all eight
scalar coordinates.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SmoothPrefix (x : E) (P : E → Prefix) : Prop where
  d : ContDiffAt ℝ 1 (fun y => (P y).d) x
  e : ContDiffAt ℝ 1 (fun y => (P y).e) x
  h6 : ContDiffAt ℝ 1 (fun y => (P y).h6) x
  h5 : ContDiffAt ℝ 1 (fun y => (P y).h5) x
  h4 : ContDiffAt ℝ 1 (fun y => (P y).h4) x
  h3 : ContDiffAt ℝ 1 (fun y => (P y).h3) x
  h2 : ContDiffAt ℝ 1 (fun y => (P y).h2) x
  h1 : ContDiffAt ℝ 1 (fun y => (P y).h1) x

theorem window.smooth {x : TrialSpace} (h : window x) : SmoothPrefix x base := by
  have t := h.rules
  have h₂ := t.rowTwo.sub ((t.d.sub t.u).mul h.rowFour)
  have h₁ := t.rowOne.sub ((t.e.sub t.v).mul h.rowFour)
  exact ⟨t.d.smooth,t.e.smooth,t.u.smooth,t.v.smooth,h.rowFour.smooth,t.w.smooth,
    h₂.smooth,h₁.smooth⟩

variable {x : E} {P : E → Prefix} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem SmoothPrefix.comp {y : F} {f : F → E} (h : SmoothPrefix (f y) P)
    (hf : ContDiffAt ℝ 1 f y) : SmoothPrefix y (fun z => P (f z)) :=
  ⟨h.d.comp _ hf,h.e.comp _ hf,h.h6.comp _ hf,h.h5.comp _ hf,
    h.h4.comp _ hf,h.h3.comp _ hf,h.h2.comp _ hf,h.h1.comp _ hf⟩

theorem SmoothPrefix.move (h : SmoothPrefix x P) {t : E → ℝ} (ht : ContDiffAt ℝ 1 t x) :
    SmoothPrefix x (fun y => vary (P y) (t y)) :=
  ⟨h.d,h.e,h.h6,h.h5,h.h4,h.h3.add ht,h.h2,h.h1⟩

theorem SmoothPrefix.u (h : SmoothPrefix x P) : ContDiffAt ℝ 1 (fun y => (P y).u) x :=
  h.h6.sub (contDiffAt_const.mul h.d)

theorem SmoothPrefix.v (h : SmoothPrefix x P) : ContDiffAt ℝ 1 (fun y => (P y).v) x :=
  h.h5.sub (contDiffAt_const.mul h.e)

theorem SmoothPrefix.h (hp : SmoothPrefix x P) : ContDiffAt ℝ 1 (fun y => (P y).h) x :=
  ((hp.h3.sub ((contDiffAt_const.mul hp.d).mul hp.e)).sub (hp.u.mul hp.e)).sub (hp.v.mul hp.d)

theorem SmoothPrefix.eta (h : SmoothPrefix x P) :
    ContDiffAt ℝ 1 (fun y => residue (P y)) x :=
  h.h.sub ((h.u.mul h.v).div_const 2)

end
end StructureCompetition.SignedGluing
