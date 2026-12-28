module

public import ARealIndexFrame.SphereSeam
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology Set
noncomputable section
variable (d : Input ℝ)

def circleF (sg : ℝ) (v : ℝ × ℝ) (z : ℝ) :=
  d.homogeneous (normU d sg v.1 z) (normW d sg v.1 z) (normL d v.2 z) z

def circleRad (sg : ℝ) (v : ℝ × ℝ) (z : ℝ) :=
  4*circleF d sg v z-z*deriv (circleF d sg v) z

theorem circle_angle_radial (sg θ z : ℝ) :
    circleRad d sg (circlePoint θ) z=radial (sphereF d sg) θ z := rfl

theorem circle_local_radial (sg ep s z : ℝ) :
    circleRad d sg (localCos ep s,s) z=radial (localF d sg ep) s z := rfl

theorem circleRad_zero (sg : ℝ) (v : ℝ × ℝ) :
    circleRad d sg v 0=4*boundaryCircleVal d sg v := by
  unfold circleRad circleF boundaryCircleVal Input.homogeneous
  simp

theorem circleF_smooth (sg : ℝ) (p : (ℝ × ℝ) × ℝ) (hz : near d p.2) :
    ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => circleF d sg q.1 q.2) p := by
  obtain ⟨ha,hb⟩ := near_pos d p.2 hz
  have ha' : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => alpha d q.2) p := by
    unfold alpha
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => (1-eta d*q.2^2)/2) p).sqrt ha.ne'
  have hb' : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => beta0 d q.2) p := by
    unfold beta0
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => (1+eta d*q.2^2)/2) p).sqrt hb.ne'
  have hu : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => normU d sg q.1.1 q.2) p := by
    unfold normU invU
    fun_prop
  have hw : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => normW d sg q.1.1 q.2) p := by
    unfold normW invW
    split <;> fun_prop
  have hl : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => normL d q.1.2 q.2) p := by
    unfold normL beta
    fun_prop
  unfold circleF Input.homogeneous Input.quart Input.cubic Input.quadratic Input.linear
  fun_prop

theorem circle_partial_fderiv (sg : ℝ) (p : (ℝ × ℝ) × ℝ) (hz : near d p.2) :
    deriv (circleF d sg p.1) p.2 =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => circleF d sg q.1 q.2) p (0,1) := by
  have H := ((circleF_smooth d sg p hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  simpa [Function.comp_def] using H.deriv

theorem circleRad_cont_at (sg : ℝ) (p : (ℝ × ℝ) × ℝ) (hz : near d p.2) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℝ => circleRad d sg q.1 q.2) p := by
  have h := circleF_smooth d sg p hz
  have hnear : ∀ᶠ q in 𝓝 p, near d q.2 := by
    unfold near
    exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hz
  have hder := h.fderiv_right (m:=1) (by norm_num)
  have hdz : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => deriv (circleF d sg q.1) q.2) p := by
    apply (hder.clm_apply (contDiffAt_const (c:=((0,1): (ℝ × ℝ) × ℝ)))).continuousAt.congr_of_eventuallyEq
    filter_upwards [hnear] with q hq
    exact circle_partial_fderiv d sg q hq
  unfold circleRad
  have hF := h.continuousAt
  fun_prop

theorem unitCircle_compact : IsCompact unitCircle := by
  have hc : IsClosed unitCircle := by
    unfold unitCircle
    exact isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0:ℝ × ℝ) 1).of_isClosed_subset hc
  intro v hv
  change v.1^2+v.2^2=1 at hv
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg v.2],by nlinarith [sq_nonneg v.2]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg v.1],by nlinarith [sq_nonneg v.1]⟩⟩

theorem circle_exclusion (sg : ℝ)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O)
    (hr : ∀ v∈unitCircle, circleRad d sg v 0=0 → v∈O) :
    ∃ δ : ℝ, 0<δ ∧ ∀ z, |z|<δ → ∀ v∈unitCircle, circleRad d sg v z=0 → v∈O := by
  let K := unitCircle ∩ Oᶜ
  have hK : IsCompact K := unitCircle_compact.inter_right hO.isClosed_compl
  let U : Set ((ℝ × ℝ) × ℝ) := {p | circleRad d sg p.1 p.2≠0}
  have hsub : K ×ˢ ({0}:Set ℝ) ⊆ interior U := by
    intro p hp
    have hz : p.2=0 := hp.2
    have hv : p.1∈K := hp.1
    have hn : circleRad d sg p.1 0≠0 := fun h0 => hv.2 (hr _ hv.1 h0)
    have hh : U∈𝓝 (p.1,0) :=
      (circleRad_cont_at d sg (p.1,0) (by simp [near])).eventually_ne hn
    rw [mem_interior_iff_mem_nhds]
    rwa [←hz] at hh
  obtain ⟨V,W,hV,hW,hKV,h0W,hVW⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hW 0 (h0W (by simp))
  refine ⟨δ,hδ,?_⟩
  intro z hz v hv hzero
  by_contra hnot
  have hkv : v∈K := ⟨hv,hnot⟩
  have hzW : z∈W := hball (by simpa [Metric.mem_ball,Real.dist_eq] using hz)
  have hn : (v,z)∈U := interior_subset (hVW ⟨hKV hkv,hzW⟩)
  exact hn hzero

end
end MultiplicationBudget.ARealIndex.Sphere
