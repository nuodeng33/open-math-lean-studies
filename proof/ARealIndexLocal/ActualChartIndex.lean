module

public import ARealIndexLocal.ActualPullback
public import ARealIndexLocal.ActualChartZeros
public import AResultantRegular.Generic
public import ARealIndexLocal.DiskSum

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam AResultant.Generic Filter Topology Set unitInterval
open MultiplicationBudget.AResultant MultiplicationBudget.AEndWinding MultiplicationBudget.ARealIndex.Sphere
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable (d : Input ℝ)

theorem stationary_chart_data (hop : specialize d actualFullOpen≠0)
    (p : ℝ × ℝ × ℝ) (hs : d.stationary p.1 p.2.1 p.2.2) :
    p.1≠0 ∧ chartField d (p.1,p.2.2)=0 ∧ d.hessian p.1 p.2.2≠0 := by
  have hG := (actual_principal_conditions d _ hop).1
  obtain ⟨g,hg⟩ := ((d.stationary_iff hG.k hG.smooth).mp hs).exists
  let x : Point ℝ := ⟨p.1,p.2.1,p.2.2,g⟩
  have hx : d.system x := (d.high_system x hG.k).mp hg
  obtain ⟨_,_,hu,hH⟩ := Regular.actualFullOpen_hessian d hop x hx
  obtain ⟨_,_,hfx,hfy⟩ := (d.chart_system hG.k hu g).mp hx
  have hru : d.ru p.1 p.2.2=0 := (mul_eq_zero.mp hfx).resolve_left (pow_ne_zero _ hu)
  have hrl : d.rl p.1 p.2.2=0 := (mul_eq_zero.mp hfy).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))
  exact ⟨hu,Prod.ext hru hrl,hH⟩

def hessianSign (p : ℝ × ℝ × ℝ) : ℤ := if 0<d.hessian p.1 p.2.2 then 1 else -1

theorem disk_field_derivative (hop : specialize d actualFullOpen≠0)
    (hη : eta d<0) (sg : ℝ) (hsg : sg^2=1) (p : ℝ × ℝ)
    (hz : planeField (diskPotential d sg) p=0) :
    ∃ a b c e : ℝ, HasFDerivAt (planeField (diskPotential d sg)) (lin2 a b c e) p ∧
      det2 a b c e≠0 ∧ (0<det2 a b c e ↔ 0<d.hessian (diskB d sg p).1 (diskB d sg p).2.2) := by
  have hG := (actual_principal_conditions d _ hop).1
  have hs := (disk_chart_zero d hG.t hG.smooth hη sg hsg p).mp hz
  obtain ⟨hu,hW,hH⟩ := stationary_chart_data d hop (diskB d sg p) hs
  obtain ⟨a,b,c,e,hder,hD,hsgn,_⟩ := restricted_actual_derivative d (diskB d sg) (diskC d) p
    (diskB_smooth d sg hη p) ((diskC_smooth d _).differentiableAt (by norm_num))
    (Filter.Eventually.of_forall (diskB_surface d hG.t hη sg hsg))
    (Filter.Eventually.of_forall (diskC_diskB d hG.t sg)) hu hW hH
  exact ⟨a,b,c,e,hder,hD,hsgn⟩

theorem ring_field_derivative (hop : specialize d actualFullOpen≠0)
    (hη : 0<eta d) (m : ℝ) (p : ℝ × ℝ) (hp : 0<rad2 p)
    (hz : planeField (ringPotential d m) p=0) :
    ∃ a b c e : ℝ, HasFDerivAt (planeField (ringPotential d m)) (lin2 a b c e) p ∧
      det2 a b c e≠0 ∧ (0<det2 a b c e ↔ 0<d.hessian (ringB d m p).1 (ringB d m p).2.2) := by
  have hG := (actual_principal_conditions d _ hop).1
  have hs := (ring_chart_zero d hG.t hG.smooth hη m p hp).mp hz
  obtain ⟨hu,hW,hH⟩ := stationary_chart_data d hop (ringB d m p) hs
  have hpNear : ∀ᶠ q in 𝓝 p, 0<rad2 q :=
    continuousAt_const.eventually_lt (rad2_smooth p hp).continuousAt hp
  have hr : 0<rad2 (std d (ringB d m p)).2 := by
    unfold ringB
    rw [std_unstd d hG.t,ringBack_rad _ _ hη p hp]
    positivity
  obtain ⟨a,b,c,e,hder,hD,hsgn,_⟩ := restricted_actual_derivative d (ringB d m) (ringC d m) p
    (ringB_smooth d m hη p hp) ((ringC_smooth d m _ hr).differentiableAt (by norm_num))
    (hpNear.mono (ringB_surface d hG.t hη m))
    (hpNear.mono (ringC_ringB d hG.t hη m)) hu hW hH
  exact ⟨a,b,c,e,hder,hD,hsgn⟩

theorem actual_disk_polar_local (hop : specialize d actualFullOpen≠0)
    (hη : eta d<0) (sg : ℝ) (hsg : sg^2=1) (q : ℝ × ℝ) (hq : 0<q.1)
    (hz : planeField (diskPotential d sg) (polarMap q)=0) :
    AIndexGeometry.hasLocalIndex (polarPull (diskPotential d sg)) q (hessianSign d (diskB d sg (polarMap q))) := by
  obtain ⟨a,b,c,e,hder,hD,hsgn⟩ := disk_field_derivative d hop hη sg hsg _ hz
  have H := polar_field_local_index (planeField (diskPotential d sg)) q hq a b c e hD hz hder
    1 (by norm_num) (fun p _=>planeField_contAt _ _ (diskPotential_smooth d sg hη p))
  have H' : AIndexGeometry.hasLocalIndex (polarPull _) q (if 0 < det2 a b c e then 1 else -1) := H
  simpa only [hessianSign,←hsgn] using H'

theorem actual_ring_polar_local (hop : specialize d actualFullOpen≠0)
    (hη : 0<eta d) (m : ℝ) (q : ℝ × ℝ) (hq : 0<q.1)
    (hz : planeField (ringPotential d m) (polarMap q)=0) :
    AIndexGeometry.hasLocalIndex (polarPull (ringPotential d m)) q (hessianSign d (ringB d m (polarMap q))) := by
  have hr : 0<rad2 (polarMap q) := by rw [show rad2 (polarMap q)=q.1 from polar_rad _ _ hq.le]; exact hq
  obtain ⟨a,b,c,e,hder,hD,hsgn⟩ := ring_field_derivative d hop hη m _ hr hz
  have hnear : ∀ᶠ p in 𝓝 (polarMap q), 0<rad2 p :=
    continuousAt_const.eventually_lt (rad2_smooth _ hr).continuousAt hr
  obtain ⟨ρ,hρ,Hρ⟩ := Metric.eventually_nhds_iff.mp hnear
  have Hcont (p : ℝ × ℝ) (hp : ‖p-polarMap q‖<ρ) : ContinuousAt (planeField (ringPotential d m)) p :=
    planeField_contAt _ _ (ringPotential_smooth d m hη p (Hρ (by simpa only [dist_eq_norm] using hp)))
  have H := polar_field_local_index (planeField (ringPotential d m)) q hq a b c e hD hz hder ρ hρ Hcont
  have H' : AIndexGeometry.hasLocalIndex (polarPull _) q (if 0 < det2 a b c e then 1 else -1) := H
  simpa only [hessianSign,←hsgn] using H'

theorem actual_disk_center_local (hop : specialize d actualFullOpen≠0)
    (hη : eta d<0) (sg : ℝ) (hsg : sg^2=1)
    (hz : planeField (diskPotential d sg) 0=0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ →
      ∃ (hc : Continuous (localMapVector (planeField (diskPotential d sg)) 0 r))
        (hn : ∀ t, localMapVector (planeField (diskPotential d sg)) 0 r t≠0),
      loopWinding (pairLoop _ hc hn (localMapVector_closed _ 0 r))=hessianSign d (diskB d sg 0) := by
  obtain ⟨a,b,c,e,hder,hD,hsgn⟩ := disk_field_derivative d hop hη sg hsg 0 hz
  have H := local_map_winding (planeField (diskPotential d sg)) 0 a b c e hD hz hder
    1 (by norm_num) (fun p _=>planeField_contAt _ _ (diskPotential_smooth d sg hη p))
  simpa only [hessianSign,←hsgn] using H

end
end MultiplicationBudget.ARealIndexLocal
