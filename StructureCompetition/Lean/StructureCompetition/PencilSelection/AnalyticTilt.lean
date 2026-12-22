module

public import StructureCompetition.PencilSelection.TiltSystem

/-!
# Analytic regularity of the tilted system

PENCIL-SELECTION.md §3. All open inequalities include the two
original divisors, expressed without poles in the new parameters.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a : Z}
variable (D : Chart) (P : Prefix) {m w u : Z → ℝ}

theorem analytic_tilt (hm : ContDiffAt ℝ ω m a) (hw : ContDiffAt ℝ ω w a)
    (hu : ContDiffAt ℝ ω u a) :
    EntryAnalytic (fun z => D.tiltM P (m z) (w z) (u z)) a ∧
    EntryAnalytic (fun z => D.tiltN P (m z) (w z) (u z)) a := by
  have ha : EntryAnalytic (fun z => D.mean P (m z) (w z)) a :=
    (EntryAnalytic.const _).offset (analytic_fiber D P hm) (hw.pow 2)
  have hb : EntryAnalytic (fun z => D.change P (m z)) a :=
    (EntryAnalytic.const _).offset (EntryAnalytic.const _) (contDiffAt_const.mul hm)
  have hc : ContDiffAt ℝ ω (fun z => factorAt (w z^2*u z) (m z)) a :=
    contDiffAt_const.sub (((hw.pow 2).mul hu).mul hm)
  exact ⟨(ha.scale hc).offset hb ((hw.pow 2).mul hu),(hb.scale hc).offset ha hu⟩

variable {D P}

theorem TiltGuard.persistence (h : TiltGuard D P (m a) (w a) (u a))
    (hm : ContDiffAt ℝ ω m a) (hw : ContDiffAt ℝ ω w a) (hu : ContDiffAt ℝ ω u a) :
    ∀ᶠ z in 𝓝 a, TiltGuard D P (m z) (w z) (u z) := by
  obtain ⟨ha,hb⟩ := analytic_tilt D P hm hw hu
  have hc : ContDiffAt ℝ ω (fun z => factorAt (w z^2*u z) (m z)) a :=
    contDiffAt_const.sub (((hw.pow 2).mul hu).mul hm)
  filter_upwards [continuousAt_const.eventually_lt ha.p.continuousAt h.mean,
    continuousAt_const.eventually_lt (ha.offset hb hw).p.continuousAt h.plus,
    continuousAt_const.eventually_lt (ha.offset hb hw.neg).p.continuousAt h.minus,
    (analytic_wedge hb.b ha.b).continuousAt.eventually_ne h.det,
    continuousAt_const.eventually_lt (hc.sub (hw.mul hu)).continuousAt h.left,
    continuousAt_const.eventually_lt (hc.add (hw.mul hu)).continuousAt h.right]
    with z hm' hp' hn' hd' hl' hr'
  exact ⟨hm',hp',hn',hd',hl',hr'⟩

theorem TiltGuard.analytic (h : TiltGuard D P (m a) (w a) (u a))
    (hm : ContDiffAt ℝ ω m a) (hw : ContDiffAt ℝ ω w a) (hu : ContDiffAt ℝ ω u a) :
    ContDiffAt ℝ ω (fun z => D.leftSlope P (m z) (w z) (u z)) a ∧
    ContDiffAt ℝ ω (fun z => D.rightSlope P (m z) (w z) (u z)) a ∧
    ContDiffAt ℝ ω (fun z => D.tiltEquation P (m z) (w z) (u z)) a := by
  obtain ⟨ha,hb⟩ := analytic_tilt D P hm hw hu
  have hc := ha.offset hb hw
  have hd := ha.offset hb hw.neg
  have hv := (ha.b.fst.mul hb.b.snd).add (ha.b.snd.mul hb.b.fst)
  have hx := (analytic_crossTerm hc.b).div hc.p h.plus.ne'
  have hy := (analytic_crossTerm hd.b).div hd.p h.minus.ne'
  have hg : ContDiffAt ℝ ω (fun z => D.gapU P (m z) (w z) (u z)) a :=
    ((hv.sub (((hx.add hy).div_const 2).mul hb.p)).div ha.p h.mean.ne').sub hb.w
  have hs : ContDiffAt ℝ ω (fun z => D.sideU P (m z) (w z) (u z)) a :=
    hb.z.add (hg.smul contDiffAt_const)
  obtain ⟨hi,hj⟩ := analytic_coefs hb.b ha.b hs h.det
  refine ⟨hi.add (hw.mul hj),hi.sub (hw.mul hj),?_⟩
  exact hg.sub (contDiffAt_const.mul
    ((hb.p.mul ((hi.pow 2).add ((hw.pow 2).mul (hj.pow 2)))).add
      (((contDiffAt_const.mul ha.p).mul hi).mul hj)))

end
end StructureCompetition.PencilSelection
