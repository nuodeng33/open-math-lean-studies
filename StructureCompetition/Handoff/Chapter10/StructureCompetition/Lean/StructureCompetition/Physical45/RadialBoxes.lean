module

public import StructureCompetition.Physical45.RadialCuts

/-! A compact-box test only needs its own zeros. It includes all boundary and singular candidates. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

variable {y : Center} {K : Set Normal} {w : Cubic} {n : ℕ} {z : Fin n → Normal}

structure BoxList (y : Center) (K : Set Normal) (w : Cubic) (z : Fin n → Normal) : Prop where
  compact : IsCompact K
  complete : ∀ a ∈ K, y.physicalMap chart (0,a) = nil w → ∃ i, z i = a
  roots : ∀ i, y.physicalMap chart (0,z i) = nil w
  inside : ∀ i, z i ∈ interior K
  legal : ∀ i, Marks45.Strict (chart (z i))
  regular : ∀ i, Regular (y.physicalMap chart) (0,z i)
  separate : Function.Injective fun i => (z i).1

lemma BoxList.exact (h : BoxList y K w z) :
    ∃ δ > 0, ∀ᶠ q in 𝓝 ((0:ℝ),nil w),
      Exact K (y.physicalMap chart) (y.physicalShape chart) (guards chart) n δ q.1 q.2 := by
  have c : Central K (y.physicalMap chart) (nil w) (y.physicalShape chart) (guards chart) 0 z := by
    refine ⟨h.compact,fun _ _ => y.path_smooth.continuous.continuousAt,h.complete,
      h.roots,h.inside,fun i => guards_open.mem_nhds (h.legal i),
      fun _ => y.pattern_smooth.continuous.continuousAt,?_⟩
    simpa only [chart_zero] using h.separate
  obtain ⟨δ,hd,hq⟩ := c.targets (fun _ => y.path_smooth.contDiffAt.analyticAt) h.regular
  refine ⟨δ,hd,?_⟩
  filter_upwards [hq] with q g
  rw [Nat.card_fin] at g
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2⟩

variable {a b η L : ℝ} {x : Fin 10 → Normal}

def pick (m : Fin 11) (i : Fin m.val) : Fin 10 := ⟨i.val,by omega⟩

lemma BoxList.trim (h : BoxList y (box b η L) w x) (lt : a < b)
    (sl : ∀ i, Slack η L (x i)) {m : Fin 11} (cut : Cut m a x) :
    BoxList y (box a η L) w (x ∘ pick m) := by
  refine ⟨compact_box _ _ _,?_,fun i => h.roots (pick m i),?_,
    fun i => h.legal (pick m i),fun i => h.regular (pick m i),?_⟩
  · intro u hu eq
    obtain ⟨i,rfl⟩ := h.complete u ((nesting lt _ _).2 hu) eq
    have hi : i.val < m.val := lt_of_not_ge fun le =>
      ((cut i).2 le).not_ge (show dist (x i).1 centralShape ≤ a from hu.1)
    exact ⟨⟨i.val,hi⟩,rfl⟩
  · intro i
    have r := sl (pick m i)
    exact strictly_inside ((cut (pick m i)).1 i.isLt) r.1 r.2.1 r.2.2
  intro i j e
  have eq : pick m i = pick m j := h.separate e
  exact Fin.ext (congrArg (@Fin.val 10) eq)

end
end StructureCompetition.Physical45.Radial
