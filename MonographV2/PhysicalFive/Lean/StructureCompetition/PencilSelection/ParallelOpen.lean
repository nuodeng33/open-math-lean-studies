module

public import StructureCompetition.PencilSelection.ParallelScale

/-!
# Openness of the parallel guards and persistence of the last row

The symmetric scaled entries are polynomial in inverse separation
and midpoint. Only the displayed three positive denominators and
the two-by-two determinant enter the continuity argument.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure EntryContinuous (E : Pair → Entry) : Prop where
  p : Continuous (fun z => (E z).p)
  b : Continuous (fun z => (E z).b)
  z : Continuous (fun x => (E x).z)
  w : Continuous (fun z => (E z).w)

theorem EntryContinuous.offset {E F : Pair → Entry} {u : Pair → ℝ}
    (h : EntryContinuous E) (g : EntryContinuous F) (hu : Continuous u) :
    EntryContinuous (fun z => (E z).offset (F z) (u z)) :=
  ⟨h.p.add (hu.mul g.p),h.b.add (hu.smul g.b),h.z.add (hu.smul g.z),h.w.add (hu.mul g.w)⟩

theorem EntryContinuous.const (E : Entry) : EntryContinuous (fun _ => E) :=
  ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩

variable (D : Chart) (P : Prefix)

theorem mean_cont : EntryContinuous (fun z : Pair => D.mean P z.2 z.1) := by
  have hf : EntryContinuous (fun z : Pair => D.fiber P z.2) :=
    ⟨(fiber_p D P).comp continuous_snd,(fiber_b D P).comp continuous_snd,
     (fiber_z D P).comp continuous_snd,(fiber_w D P).comp continuous_snd⟩
  exact (EntryContinuous.const _).offset hf (continuous_fst.pow 2)

theorem change_cont : EntryContinuous (fun z : Pair => D.change P z.2) :=
  (EntryContinuous.const _).offset (EntryContinuous.const _) (continuous_const.mul continuous_snd)

theorem plus_cont : EntryContinuous (fun z : Pair => D.atPlus P z.2 z.1) :=
  (mean_cont D P).offset (change_cont D P) continuous_fst

theorem minus_cont : EntryContinuous (fun z : Pair => D.atMinus P z.2 z.1) :=
  (mean_cont D P).offset (change_cont D P) continuous_fst.neg

variable {D P} {m w : ℝ}

theorem ParallelGuard.gap_cont (h : ParallelGuard D P m w) :
    ContinuousAt (fun z : Pair => D.gapD P z.2 z.1) (w,m) := by
  have hm := mean_cont D P
  have hn := change_cont D P
  have ha := plus_cont D P
  have hb := minus_cont D P
  have hc := ((hm.b.fst.mul hn.b.snd).add (hm.b.snd.mul hn.b.fst)).continuousAt (x := (w,m))
  have hx := ((ha.b.fst.mul ha.b.snd).continuousAt (x := (w,m))).div ha.p.continuousAt h.plus.ne'
  have hy := ((hb.b.fst.mul hb.b.snd).continuousAt (x := (w,m))).div hb.p.continuousAt h.minus.ne'
  exact ((hc.sub (((hx.add hy).div_const 2).mul hn.p.continuousAt)).div hm.p.continuousAt
    h.mean.ne').sub hn.w.continuousAt

theorem ParallelGuard.slopes_cont (h : ParallelGuard D P m w) :
    ContinuousAt (fun z : Pair => D.middle P z.2 z.1) (w,m) ∧
      ContinuousAt (fun z : Pair => D.twist P z.2 z.1) (w,m) := by
  have ha := (mean_cont D P).b.continuousAt (x := (w,m))
  have hb := (change_cont D P).b.continuousAt (x := (w,m))
  have hc : ContinuousAt (fun z : Pair => D.sideRhs P z.2 z.1) (w,m) :=
    (change_cont D P).z.continuousAt.add (h.gap_cont.smul continuousAt_const)
  exact ⟨(wedge_at hc ha).div (wedge_at hb ha) h.det,
    (wedge_at hb hc).div (wedge_at hb ha) h.det⟩

theorem ParallelGuard.last_cont (h : ParallelGuard D P m w) :
    ContinuousAt (fun z : Pair => D.lastEquation P z.2 z.1) (w,m) := by
  have ha := (mean_cont D P).p.continuousAt (x := (w,m))
  have hb := (change_cont D P).p.continuousAt (x := (w,m))
  have hc := h.gap_cont
  obtain ⟨hl,ht⟩ := h.slopes_cont
  simp only [Chart.lastEquation]
  fun_prop

theorem ParallelGuard.open_near (h : ParallelGuard D P m w) :
    ∀ᶠ z : Pair in 𝓝 (w,m), ParallelGuard D P z.2 z.1 := by
  have hm := (mean_cont D P).p.continuousAt (x := (w,m))
  have hp := (plus_cont D P).p.continuousAt (x := (w,m))
  have hn := (minus_cont D P).p.continuousAt (x := (w,m))
  have he := wedge_at ((change_cont D P).b.continuousAt (x := (w,m)))
    (mean_cont D P).b.continuousAt
  filter_upwards [continuousAt_const.eventually_lt hm h.mean,
    continuousAt_const.eventually_lt hp h.plus,continuousAt_const.eventually_lt hn h.minus,
    he.eventually_ne h.det] with z ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

theorem GoodInfinity.initial (h : GoodInfinity D P) (m : ℝ) : ParallelGuard D P m 0 := by
  refine ⟨?_,?_,?_,h.moving_det m⟩
  · rw [mean_zero]
    exact one_pos
  · rw [Chart.atPlus,offset_zero,mean_zero]
    exact one_pos
  rw [Chart.atMinus,neg_zero,offset_zero,mean_zero]
  exact one_pos

theorem GoodInfinity.solve (h : GoodInfinity D P) (hh : P.h ≠ 0)
    {U : Pair → Prop} (hu : ∀ᶠ z in 𝓝 ((0:ℝ),D.midpoint P), U z) :
    ∀ᶠ w in 𝓝 (0:ℝ), ∃ m : ℝ, D.lastEquation P m w = 0 ∧
      ParallelGuard D P m w ∧ U (w,m) := by
  have hm := h.midSlope_ne hh
  have hr : D.midSlope P * D.midpoint P + D.midConstant P = 0 := by
    rw [Chart.midpoint,mul_div_cancel₀ _ hm,neg_add_cancel]
  have he := (h.initial (D.midpoint P)).open_near
  exact persistent_crossing (f := fun z => D.lastEquation P z.2 z.1)
    (G := fun z => ParallelGuard D P z.2 z.1 ∧ U z)
    hm hr (h.affine hh) (he.mono fun _ hh => hh.last_cont) (he.and hu)

end
end StructureCompetition.PencilSelection
