module

public import StructureCompetition.PencilSelection.LocalTilt

/-!
# Real analytic polynomial-valued data by coefficients

PENCIL-SELECTION.md §3. The topology and regularity requirements
are taken on each ordinary coefficient. In the eventual application
every polynomial is in a fixed finite degree space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a : Z}
variable {f g : Z → ℝ[X]} {s : Z → ℝ}

/-- Analyticity of each scalar coefficient at the given parameter. -/
def AnalyticRows (f : Z → ℝ[X]) (a : Z) : Prop :=
  ∀ n : ℕ, ContDiffAt ℝ ω (fun z => (f z).coeff n) a

theorem AnalyticRows.const (F : ℝ[X]) : AnalyticRows (fun _ => F) a :=
  fun _ => contDiffAt_const

theorem AnalyticRows.add (hf : AnalyticRows f a) (hg : AnalyticRows g a) :
    AnalyticRows (fun z => f z+g z) a := by
  intro n
  simp only [coeff_add]
  exact (hf n).add (hg n)

theorem AnalyticRows.sub (hf : AnalyticRows f a) (hg : AnalyticRows g a) :
    AnalyticRows (fun z => f z-g z) a := by
  intro n
  simp only [coeff_sub]
  exact (hf n).sub (hg n)

theorem AnalyticRows.scale (hf : AnalyticRows f a) (hs : ContDiffAt ℝ ω s a) :
    AnalyticRows (fun z => C (s z)*f z) a := by
  intro n
  simp only [coeff_C_mul]
  exact hs.mul (hf n)

theorem AnalyticRows.mul (hf : AnalyticRows f a) (hg : AnalyticRows g a) :
    AnalyticRows (fun z => f z*g z) a := by
  intro n
  simp only [coeff_mul]
  exact ContDiffAt.sum fun i _ => (hf i.1).mul (hg i.2)

theorem AnalyticRows.comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → Z} {b : X} (hf : AnalyticRows f (u b)) (hu : ContDiffAt ℝ ω u b) :
    AnalyticRows (f ∘ u) b := fun i => (hf i).comp b hu

variable (P : Prefix) {E : Z → Entry}

theorem analytic_low {x y z : Z → ℝ}
    (hx : ContDiffAt ℝ ω x a) (hy : ContDiffAt ℝ ω y a) (hz : ContDiffAt ℝ ω z a) :
    AnalyticRows (fun v => P.low (x v) (y v) (z v)) a :=
  (((AnalyticRows.const _).scale hx).add ((AnalyticRows.const _).scale hy)).add
    ((AnalyticRows.const _).scale hz)

theorem EntryAnalytic.rows (h : EntryAnalytic E a) :
    AnalyticRows (fun z => P.rows (E z).rows) a :=
  ((((AnalyticRows.const _).scale h.p).add
    ((AnalyticRows.const _).scale (contDiffAt_const.mul h.b.fst))).add
    ((AnalyticRows.const _).scale (contDiffAt_const.mul h.b.snd))).add
    (analytic_low P (contDiffAt_const.mul h.z.fst) (contDiffAt_const.mul h.z.snd)
      (contDiffAt_const.mul h.w))

theorem EntryAnalytic.error (h : EntryAnalytic E a) (hh : P.h ≠ 0)
    (hp : (E a).p ≠ 0) (hs : ContDiffAt ℝ ω s a) :
    AnalyticRows (fun z => (E z).error P (s z)) a := by
  simp only [error_formula P hh]
  exact analytic_low P
    (((h.z.fst.sub (hs.mul h.b.fst)).add
      ((contDiffAt_const.mul h.p).mul (hs.pow 2))).div_const _)
    (((h.z.snd.sub (hs.mul h.b.snd)).add
      ((contDiffAt_const.mul h.p).mul (hs.pow 2))).div_const _)
    (((h.w.sub ((analytic_crossTerm h.b).div h.p hp)).add
      ((contDiffAt_const.mul h.p).mul (hs.pow 2))).div_const _)

theorem EntryAnalytic.operand (h : EntryAnalytic E a) (hp : 0 < (E a).p)
    (hs : ContDiffAt ℝ ω s a) :
    AnalyticRows (fun z => P.operand ((E z).input (s z))) a := by
  have hr := h.p.sqrt hp.ne'
  have hn := (Real.sqrt_pos.mpr hp).ne'
  exact ((((AnalyticRows.const _).scale hr).add ((AnalyticRows.const _).scale
    (hs.mul hr))).add ((AnalyticRows.const _).scale (h.b.fst.div hr hn))).add
      ((AnalyticRows.const _).scale (h.b.snd.div hr hn))

end
end StructureCompetition.PencilSelection
