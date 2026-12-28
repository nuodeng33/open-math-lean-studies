module

public import ARealIndex.SphereScaledChain
public import ARealIndex.SphereEscape
public import ARealIndex.ExhaustionAtSmall
public import ARealIndex.SphereAxialComplete

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology
noncomputable section
variable (d : Input ℝ)

theorem sphereU_complete_small (h : d.General) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (hu : localU d sg ep 0 0≠0) (r₀ : ℝ) (hr₀ : 0<r₀) :
    ∃ a δ : ℝ, 0<a ∧ a<r₀ ∧ 0<δ ∧ ∀ t, t≠0 → |t|<δ →
      (∃! x : ℝ, |x|<a ∧ radial (localF d sg ep) x (t^3)=0) ∧
      ∀ x, |x|<a → radial (localF d sg ep) x (t^3)=0 →
        0<coeffU d sg ep*dx (radial (localF d sg ep)) x (t^3) ∧
        0<coeffU d sg ep*dx (localF d sg ep) x (t^3) := by
  obtain ⟨a,ha,H⟩ := extent_U d sg ep hu
  let a₀ := min a (r₀/2)
  have ha₀ : 0<a₀ := lt_min ha (by positivity)
  obtain ⟨hc,hb⟩ := coeffU_ne d h sg ep hu
  have hh := exhaust_axial_at_small (localF d sg ep) (scaledSphereU d sg ep) _ _ hc hb a₀ ha₀ (sphere_escape_U d h sg ep hsg hep hu) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨a',δ,ha',ha'a,hδ,H'⟩ := hh
    exact ⟨a',δ,ha',by linarith [ha'a.trans (min_le_right a (r₀/2))],hδ,H'⟩
  · intro y
    apply scaledSphereU_smooth d sg ep (0,y)
    · norm_num
    · simp [near]
    · simpa [U] using hu
  · intro t y ht hz
    obtain ⟨hs,hn,hu'⟩ := H (t*y) (t^3) (ht.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))
    exact scaledSphereU_smooth d sg ep (t,y) hs hn hu'
  · intro t y ht hx hz
    obtain ⟨hs,hn,hu'⟩ := H (t*y) (t^3) (hx.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))
    exact sphere_scaled_chain_U d h.t sg ep t y hsg hep ht hs hn hu'
  · intro y; exact (scaledSphereU_limits d sg ep y).1
  · intro y; exact (scaledSphereU_limits d sg ep y).2

theorem sphereW_complete_small (h : d.General) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (hw : localW d sg ep 0 0≠0) (r₀ : ℝ) (hr₀ : 0<r₀) :
    ∃ a δ : ℝ, 0<a ∧ a<r₀ ∧ 0<δ ∧ ∀ t, t≠0 → |t|<δ →
      (∃! x : ℝ, |x|<a ∧ radial (localF d sg ep) x (t^3)=0) ∧
      ∀ x, |x|<a → radial (localF d sg ep) x (t^3)=0 →
        0<coeffW d sg ep*dx (radial (localF d sg ep)) x (t^3) ∧
        0<coeffW d sg ep*dx (localF d sg ep) x (t^3) := by
  obtain ⟨a,ha,H⟩ := extent_W d sg ep hw
  let a₀ := min a (r₀/2)
  have ha₀ : 0<a₀ := lt_min ha (by positivity)
  obtain ⟨hc,hb⟩ := coeffW_ne d h sg ep hw
  have hh := exhaust_axial_at_small (localF d sg ep) (scaledSphereW d sg ep) _ _ hc hb a₀ ha₀ (sphere_escape_W d h sg ep hsg hep hw) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨a',δ,ha',ha'a,hδ,H'⟩ := hh
    exact ⟨a',δ,ha',by linarith [ha'a.trans (min_le_right a (r₀/2))],hδ,H'⟩
  · intro y
    apply scaledSphereW_smooth d sg ep (0,y)
    · norm_num
    · simp [near]
    · simpa [W] using hw
  · intro t y ht hz
    obtain ⟨hs,hn,hw'⟩ := H (t*y) (t^3) (ht.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))
    exact scaledSphereW_smooth d sg ep (t,y) hs hn hw'
  · intro t y ht hx hz
    obtain ⟨hs,hn,hw'⟩ := H (t*y) (t^3) (hx.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))
    exact sphere_scaled_chain_W d h.t sg ep t y hsg hep ht hs hn hw'
  · intro y; exact (scaledSphereW_limits d sg ep y).1
  · intro y; exact (scaledSphereW_limits d sg ep y).2

end
end MultiplicationBudget.ARealIndex.Sphere
