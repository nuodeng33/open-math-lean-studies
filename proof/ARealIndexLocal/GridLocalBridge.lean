module

public import ARealIndexLocal.MapLocalIndex
public import ARealIndexLocal.BoundaryCut
public import AIndexGeometry.LocalSum

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem grid_phase_pair (v : ℝ × ℝ) (h : v≠0) :
    AIndexGrid.phase (pairC v)=phase v h := by
  unfold AIndexGrid.phase phase
  congr 1
  apply Circle.ext
  simp [AIndexGrid.normalized,pairC_ne v h,normCircle]

theorem phase_eq_of_eq {v w : ℝ × ℝ} (h : v=w) (hv : v≠0) (hw : w≠0) :
    phase v hv=phase w hw := by subst w; rfl

theorem polar_norm_le (R θ : ℝ) (hR : 0≤R) : ‖polar R θ‖≤R := by
  rw [polar,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hR]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hR,
    by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hR⟩

theorem local_circle_eq (R : ℝ) (t : I) : scaledCircle R t=polar R (2*Real.pi*(t:ℝ)) := by
  rfl

/-- The exact winding convention in LocalSum has a fixed starting angle a0.
    A genuinely nonzero local circle may start at any angle by free-loop homotopy. -/
theorem grid_index_of_local_map (W : (ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ) (k : ℤ)
    (hwind : ∃ δ : ℝ, 0<δ ∧ ∀ R : ℝ, 0<R → R<δ →
      ∃ (hc : Continuous (localMapVector W p R)) (hn : ∀ t, localMapVector W p R t≠0),
        loopWinding (pairLoop _ hc hn (localMapVector_closed W p R))=k)
    (ρ : ℝ) (hρ : 0<ρ) (hcont : ∀ q, ‖q-p‖<ρ → ContinuousAt W q) :
    AIndexGeometry.hasLocalIndex (fun q => pairC (W q)) p k := by
  obtain ⟨δ,hδ,H⟩ := hwind
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro R hR hsmall
  have hRδ := (lt_min_iff.mp hsmall).1
  have hRρ := (lt_min_iff.mp hsmall).2
  obtain ⟨hc,hn,hw⟩ := H R hR hRδ
  let v := fun u : ℝ => W (p+polar R (2*Real.pi*u))
  have hvc : Continuous v := by
    have hp : Continuous (fun u : ℝ => p+polar R (2*Real.pi*u)) := by unfold polar; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro u
    change ContinuousAt (W ∘ (fun u : ℝ => p+polar R (2*Real.pi*u))) u
    have hnear : ‖p+polar R (2*Real.pi*u)-p‖<ρ := by
      rw [add_sub_cancel_left]; exact (polar_norm_le R _ hR.le).trans_lt hRρ
    exact ContinuousAt.comp (f:=fun u : ℝ => p+polar R (2*Real.pi*u)) (g:=W) (hcont _ hnear) hp.continuousAt
  have hp : Function.Periodic v 1 := by
    intro u
    unfold v
    rw [show 2*Real.pi*(u+1)=2*Real.pi*u+2*Real.pi by ring,polar_periodic]
  have hne : ∀ u, v u≠0 := periodic_nonzero_of_unit v hp (fun t => by
    change W (p+polar R (2*Real.pi*(t:ℝ)))≠0
    rw [←local_circle_eq]
    exact hn t)
  let b := AIndexGeometry.a0/(2*Real.pi)
  let w : I → ℝ × ℝ := fun t => v (b+(t:ℝ))
  have hwc : Continuous w := hvc.comp (by fun_prop)
  have hwn : ∀ t, w t≠0 := fun t => hne _
  have hwe : w 1=w 0 := by simpa [w] using hp b
  have hshift := pairLoop_shift v hvc hne hp 0 b
  have hz : loopWinding (pairLoop (fun t : I => v (0+(t:ℝ))) (hvc.comp (by fun_prop)) (fun t => hne _) (by simpa using hp 0)) =
      loopWinding (pairLoop _ hc hn (localMapVector_closed W p R)) := by
    apply same_map_winding
    intro t
    change phase (v (0+(t:ℝ))) _=phase (localMapVector W p R t) _
    apply phase_eq_of_eq
    simp [v,localMapVector,local_circle_eq]
  have hW : loopWinding (pairLoop w hwc hwn hwe)=k := hshift.symm.trans (hz.trans hw)
  have he (t : I) : w t =
      W (AIndexGeometry.shift p (AIndexGeometry.circlePoint R (AIndexGeometry.a0+2*Real.pi*(t:ℝ)))) := by
    have hh : 2*Real.pi*(b+(t:ℝ))=AIndexGeometry.a0+2*Real.pi*(t:ℝ) := by
      unfold b; field_simp [Real.pi_ne_zero]
    unfold w v
    rw [hh]
    rfl
  have hphase (t : I) : phase (w t) (hwn t)=
      AIndexGrid.phase (pairC (W (AIndexGeometry.shift p (AIndexGeometry.circlePoint R (AIndexGeometry.a0+2*Real.pi*(t:ℝ)))))) := by
    rw [←he t]
    exact (grid_phase_pair (w t) (hwn t)).symm
  have hstart : phase (w 0) (hwn 0)=AIndexGrid.phase (pairC (W (AIndexGeometry.shift p (AIndexGeometry.circlePoint R AIndexGeometry.a0)))) := by
    simpa using hphase 0
  let δ' : Path (AIndexGrid.phase (pairC (W (AIndexGeometry.shift p (AIndexGeometry.circlePoint R AIndexGeometry.a0)))))
      (AIndexGrid.phase (pairC (W (AIndexGeometry.shift p (AIndexGeometry.circlePoint R AIndexGeometry.a0))))) :=
    ⟨(pairLoop w hwc hwn hwe).toContinuousMap,hstart,by
      change phase (w 1) (hwn 1)=_
      exact (phase_eq_of_eq hwe (hwn 1) (hwn 0)).trans hstart⟩
  refine ⟨δ',hphase,?_⟩
  have hsame : loopWinding δ'=loopWinding (pairLoop w hwc hwn hwe) := by
    apply same_map_winding
    intro t; rfl
  exact hsame.trans hW
end
end MultiplicationBudget.ARealIndexLocal
