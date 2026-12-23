module

public import StructureCompetition.Physical45.RadialExhaustion

/-! Uniform guard, margin and invertibility for the ten moving roots. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

variable {x : Fin 10 → Normal} {w d : Cubic} {s : Fin 10 → ℝ → Normal} {b η L : ℝ}

lemma slack_isOpen (η L : ℝ) : IsOpen {q : Normal | Slack η L q} :=
  (isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_snd.fst continuous_const).inter
      (isOpen_lt continuous_snd.snd.norm continuous_const))

lemma stable (y : Center) (hc : Centre w x)
    (hs : ∀ i, Branch (system d) (nil w) 0 (x i) (s i))
    (sl : ∀ i, Slack η L (x i)) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Slack η L (s i t) ∧ s i t ∈ interior (box b η L) ∧
      Marks45.Strict (chart (s i t)) ∧ Regular (y.physicalMap chart) (0,s i t) ∧
      y.physicalMap chart (0,s i t) = nil (w + t • d) := by
  refine eventually_all.mpr fun i => ?_
  have lim : Tendsto (s i) (𝓝 0) (𝓝 (x i)) := by rw [← (hs i).start];exact (hs i).cont
  have atPoint : (x i) ∈ interior (box b η L) :=
    strictly_inside (by rw [hc.pure,dist_self];exact hb) (sl i).1 (sl i).2.1 (sl i).2.2
  have pair : Tendsto (fun t => ((0:ℝ),s i t)) (𝓝 0) (𝓝 (0,x i)) :=
    tendsto_const_nhds.prodMk_nhds lim
  have reg := (regular_zero y (hc.regular i)).near y.path_smooth.contDiffAt.analyticAt
  filter_upwards [lim.eventually ((slack_isOpen η L).eventually_mem (sl i)),
    lim.eventually (isOpen_interior.eventually_mem atPoint),
    pair.eventually (guards_open.eventually_mem (show ((0:ℝ),x i) ∈ guards chart from hc.legal i)),
    pair.eventually reg,(hs i).solves] with t h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,(y.nil_chart _).trans ((root_shift _ _ _ _).mp h5)⟩

lemma simultaneous (y : Center) (hc : Centre w x)
    (hs : ∀ i, Branch (system d) (nil w) 0 (x i) (s i))
    (sl : ∀ i, Slack η L (x i)) (hp : 0 < η) :
    ∃ b > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), (∀ i, Slack η L (s i t)) ∧
      (StrictMono (fun i => dist (s i t).1 centralShape) →
        BoxList y (box b η L) (w + t • d) (fun i => s i t)) := by
  obtain ⟨b,hb,complete⟩ := outer hc hs hp L
  refine ⟨b,hb,?_⟩
  filter_upwards [complete,stable y hc hs sl hb] with t ht h
  refine ⟨fun i => (h i).1,fun mono => ⟨compact_box _ _ _,?_,fun i => (h i).2.2.2.2,
    fun i => (h i).2.1,fun i => (h i).2.2.1,fun i => (h i).2.2.2.1,?_⟩⟩
  · intro q hq eq
    exact ht q hq ((y.nil_chart q).symm.trans eq)
  intro i j e
  exact mono.injective (congrArg (fun z => dist z centralShape) e)

end
end StructureCompetition.Physical45.Radial
