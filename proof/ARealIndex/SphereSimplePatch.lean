module

public import ARealIndex.SphereSimple
public import ARealIndex.SpherePeriodicSlope

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology Set
noncomputable section
variable (d : Input ℝ)

theorem simple_local_complete (h : d.General) (sg θ ρ : ℝ) (hsg : sg^2=1) (hρ : 0<ρ)
    (hl : lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ=0) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ circlePoint θ∈O ∧
      O∩unitCircle⊆Metric.ball (circlePoint θ) ρ ∧
      ∃ δ>0, ∀ z, z≠0 → |z|<δ → near d z →
        (∃! v : ℝ × ℝ, v∈unitCircle ∧ v∈O ∧ circleRad d sg v z=0) ∧
        ∀ a, circlePoint a∈O → radial (sphereF d sg) a z=0 →
          0<dx (radial (sphereF d sg)) a z*dx (sphereF d sg) a z := by
  have hc : ContinuousAt circlePoint θ := by unfold circlePoint; fun_prop
  have hnear : ∀ᶠ a in 𝓝 θ, circlePoint a∈Metric.ball (circlePoint θ) ρ :=
    hc.eventually (Metric.ball_mem_nhds _ hρ)
  obtain ⟨r,hr,Hr⟩ := Metric.eventually_nhds_iff.mp hnear
  let r₀ := min r (Real.pi/2)
  have hr₀ : 0<r₀ := lt_min hr Real.pi_div_two_pos
  obtain ⟨ε,δ,hε,heps,hδ,H⟩ := simple_window d h sg θ r₀ hsg hr₀ hl
  have hε' := heps.trans_le (min_le_right _ _)
  let O := arcPatch θ ε
  refine ⟨O,arc_open θ ε,arc_center θ ε hε hε',?_,δ,hδ,?_⟩
  · intro v hv
    obtain ⟨a,ha,he⟩ := arc_angle θ ε hε hε' v hv.2 hv.1
    rw [←he]
    apply Hr (y:=a)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ha.1,ha.2,heps.trans_le (min_le_left r (Real.pi/2))]
  · intro z _ hz _
    obtain ⟨⟨a,⟨ha,hz0⟩,huniq⟩,hcross⟩ := H z hz
    refine ⟨⟨circlePoint a,⟨circlePoint_mem a,point_in_arc a θ ε hε hε' ha,?_⟩,?_⟩,?_⟩
    · rwa [circle_angle_radial]
    · intro v hv
      obtain ⟨b,hb,hv'⟩ := arc_angle θ ε hε hε' v hv.1 hv.2.1
      have hzb : radial (sphereF d sg) b z=0 := by
        rw [←circle_angle_radial,hv']
        exact hv.2.2
      rw [←hv',huniq b ⟨hb,hzb⟩]
    · intro b hb hzero
      obtain ⟨a',ha',he⟩ := arc_angle θ ε hε hε' (circlePoint b) (circlePoint_mem b) hb
      have hz' : radial (sphereF d sg) a' z=0 := by
        rw [←circle_angle_radial,he,circle_angle_radial]
        exact hzero
      obtain ⟨h1,h2⟩ := derivatives_of_same_point d sg z a' b he
      rw [←h1,←h2]
      exact hcross a' ha'

end
end MultiplicationBudget.ARealIndex.Sphere
