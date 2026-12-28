module

public import ARealIndex.SphereScaledChain
public import ARealIndex.SphereEscape
public import ARealIndex.ExhaustionAt

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology
noncomputable section
variable (d : Input ℝ)

theorem extent_U (sg ep : ℝ) (hu : localU d sg ep 0 0≠0) :
    ∃ a : ℝ, 0<a ∧ ∀ s z, |s|<a → |z|<a → |s|<1 ∧ near d z ∧ localU d sg ep s z≠0 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => localU d sg ep p.1 p.2) (0,0) := by
    unfold localU normU localCos alpha beta0 invU
    fun_prop
  have hn := hc.eventually_ne hu
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), near d p.2 := by
    unfold near
    exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), |p.1|<1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  obtain ⟨a,ha,H⟩ := Metric.eventually_nhds_iff.mp (hs.and (hnear.and hn))
  refine ⟨a,ha,?_⟩
  intro s z hs hz
  exact H (y:=(s,z)) (by rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]; exact ⟨hs,hz⟩)

theorem extent_W (sg ep : ℝ) (hw : localW d sg ep 0 0≠0) :
    ∃ a : ℝ, 0<a ∧ ∀ s z, |s|<a → |z|<a → |s|<1 ∧ near d z ∧ localW d sg ep s z≠0 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => localW d sg ep p.1 p.2) (0,0) := by
    unfold localW normW localCos alpha beta0 invW
    split <;> fun_prop
  have hn := hc.eventually_ne hw
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), near d p.2 := by
    unfold near
    exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), |p.1|<1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  obtain ⟨a,ha,H⟩ := Metric.eventually_nhds_iff.mp (hs.and (hnear.and hn))
  refine ⟨a,ha,?_⟩
  intro s z hs hz
  exact H (y:=(s,z)) (by rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]; exact ⟨hs,hz⟩)

theorem sphereU_complete (h : d.General) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (hu : localU d sg ep 0 0≠0) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ t, t≠0 → |t|<δ →
      (∃! x : ℝ, |x|<a ∧ radial (localF d sg ep) x (t^3)=0) ∧
      ∀ x, |x|<a → radial (localF d sg ep) x (t^3)=0 →
        0<coeffU d sg ep*dx (radial (localF d sg ep)) x (t^3) ∧
        0<coeffU d sg ep*dx (localF d sg ep) x (t^3) := by
  obtain ⟨a,ha,H⟩ := extent_U d sg ep hu
  obtain ⟨hc,hb⟩ := coeffU_ne d h sg ep hu
  refine exhaust_axial_at (localF d sg ep) (scaledSphereU d sg ep) _ _ hc hb a ha (sphere_escape_U d h sg ep hsg hep hu) ?_ ?_ ?_ ?_ ?_
  · intro y
    apply scaledSphereU_smooth d sg ep (0,y)
    · norm_num
    · simp [near]
    · simpa [U] using hu
  · intro t y ht hz
    obtain ⟨hs,hn,hu'⟩ := H (t*y) (t^3) ht hz
    exact scaledSphereU_smooth d sg ep (t,y) hs hn hu'
  · intro t y ht hx hz
    obtain ⟨hs,hn,hu'⟩ := H (t*y) (t^3) hx hz
    exact sphere_scaled_chain_U d h.t sg ep t y hsg hep ht hs hn hu'
  · intro y; exact (scaledSphereU_limits d sg ep y).1
  · intro y; exact (scaledSphereU_limits d sg ep y).2

theorem sphereW_complete (h : d.General) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (hw : localW d sg ep 0 0≠0) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ t, t≠0 → |t|<δ →
      (∃! x : ℝ, |x|<a ∧ radial (localF d sg ep) x (t^3)=0) ∧
      ∀ x, |x|<a → radial (localF d sg ep) x (t^3)=0 →
        0<coeffW d sg ep*dx (radial (localF d sg ep)) x (t^3) ∧
        0<coeffW d sg ep*dx (localF d sg ep) x (t^3) := by
  obtain ⟨a,ha,H⟩ := extent_W d sg ep hw
  obtain ⟨hc,hb⟩ := coeffW_ne d h sg ep hw
  refine exhaust_axial_at (localF d sg ep) (scaledSphereW d sg ep) _ _ hc hb a ha (sphere_escape_W d h sg ep hsg hep hw) ?_ ?_ ?_ ?_ ?_
  · intro y
    apply scaledSphereW_smooth d sg ep (0,y)
    · norm_num
    · simp [near]
    · simpa [W] using hw
  · intro t y ht hz
    obtain ⟨hs,hn,hw'⟩ := H (t*y) (t^3) ht hz
    exact scaledSphereW_smooth d sg ep (t,y) hs hn hw'
  · intro t y ht hx hz
    obtain ⟨hs,hn,hw'⟩ := H (t*y) (t^3) hx hz
    exact sphere_scaled_chain_W d h.t sg ep t y hsg hep ht hs hn hw'
  · intro y; exact (scaledSphereW_limits d sg ep y).1
  · intro y; exact (scaledSphereW_limits d sg ep y).2

end
end MultiplicationBudget.ARealIndex.Sphere
