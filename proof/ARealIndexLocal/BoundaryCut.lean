module

public import ARealIndexLocal.ActualBoundary
public import ARealIndexLocal.ShiftWinding

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem polar_periodic (r : ℝ) : Function.Periodic (polar r) (2*Real.pi) := by
  intro θ
  simp only [polar,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem periodic_nonzero_of_unit (v : ℝ → ℝ × ℝ) (hp : Function.Periodic v 1)
    (hn : ∀ t : I, v t≠0) : ∀ x, v x≠0 := by
  intro x
  let t : I := ⟨Int.fract x,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have he : v (t:ℝ)=v x := by
    change v (Int.fract x)=v x
    simpa only [Int.fract,mul_one] using hp.sub_int_mul_eq (x:=x) ⌊x⌋
  exact he ▸ hn t

theorem planeField_contAt (F : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ)
    (h : ContDiffAt ℝ 2 F p) : ContinuousAt (planeField F) p := by
  have hd := h.continuousAt_fderiv (by norm_num)
  exact (hd.clm_apply continuousAt_const).prodMk (hd.clm_apply continuousAt_const)

theorem planarLoop_angle_nonzero (F : (ℝ × ℝ) → ℝ) (r θ₀ : ℝ)
    (hn : ∀ t : I, planarLoopVector F r θ₀ t≠0) :
    ∀ θ, planeField F (polar r θ)≠0 := by
  let v := fun u : ℝ => planeField F (polar r (θ₀+2*Real.pi*u))
  have hp : Function.Periodic v 1 := by
    intro u
    unfold v
    rw [show θ₀+2*Real.pi*(u+1)=θ₀+2*Real.pi*u+2*Real.pi by ring,polar_periodic]
  have hne := periodic_nonzero_of_unit v hp hn
  intro θ
  have H := hne ((θ-θ₀)/(2*Real.pi))
  have he : θ₀+2*Real.pi*((θ-θ₀)/(2*Real.pi))=θ := by
    field_simp [Real.pi_ne_zero]
    ring
  simpa only [v,he] using H

attribute [local irreducible] planeField polar
theorem planarLoop_change_cut (F : (ℝ × ℝ) → ℝ) (r θ₀ θ₁ : ℝ)
    (hsm : ∀ θ, ContDiffAt ℝ 2 F (polar r θ))
    (hc : Continuous (planarLoopVector F r θ₀))
    (hn : ∀ t, planarLoopVector F r θ₀ t≠0)
    (he : planarLoopVector F r θ₀ 1=planarLoopVector F r θ₀ 0) :
    ∃ (hc' : Continuous (planarLoopVector F r θ₁))
      (hn' : ∀ t, planarLoopVector F r θ₁ t≠0)
      (he' : planarLoopVector F r θ₁ 1=planarLoopVector F r θ₁ 0),
      loopWinding (pairLoop _ hc' hn' he')=loopWinding (pairLoop _ hc hn he) := by
  let v := fun u : ℝ => planeField F (polar r (θ₀+2*Real.pi*u))
  have hpolar : Continuous (fun u : ℝ => polar r (θ₀+2*Real.pi*u)) := by
    unfold polar
    fun_prop
  have hv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro u
    change ContinuousAt (planeField F ∘ (fun u : ℝ => polar r (θ₀+2*Real.pi*u))) u
    exact ContinuousAt.comp (f:=fun u : ℝ => polar r (θ₀+2*Real.pi*u)) (g:=planeField F) (planeField_contAt F (polar r (θ₀+2*Real.pi*u)) (hsm _)) hpolar.continuousAt
  have hp : Function.Periodic v 1 := by
    intro u
    unfold v
    rw [show θ₀+2*Real.pi*(u+1)=θ₀+2*Real.pi*u+2*Real.pi by ring,polar_periodic]
  have hne := periodic_nonzero_of_unit v hp hn
  let b := (θ₁-θ₀)/(2*Real.pi)
  have h0 (t : I) : v (0+(t:ℝ))=planarLoopVector F r θ₀ t := by simp [v,planarLoopVector]
  have h1 (t : I) : v (b+(t:ℝ))=planarLoopVector F r θ₁ t := by
    change planeField F (polar r (θ₀+2*Real.pi*(b+(t:ℝ))))=planeField F (polar r (θ₁+2*Real.pi*(t:ℝ)))
    have ha : θ₀+2*Real.pi*(b+(t:ℝ))=θ₁+2*Real.pi*(t:ℝ) := by
      unfold b
      field_simp [Real.pi_ne_zero]
      ring
    rw [ha]
  have H := pairLoop_shift v hv hne hp 0 b
  have hc' : Continuous (planarLoopVector F r θ₁) := by
    rw [show planarLoopVector F r θ₁=fun t : I => v (b+(t:ℝ)) by funext t; exact (h1 t).symm]
    exact hv.comp (by fun_prop)
  have hn' (t : I) : planarLoopVector F r θ₁ t≠0 := (h1 t) ▸ hne _
  have he' : planarLoopVector F r θ₁ 1=planarLoopVector F r θ₁ 0 := by
    simpa [planarLoopVector] using congrArg (planeField F) (polar_periodic r θ₁)
  refine ⟨hc',hn',he',?_⟩
  have hl : loopWinding (pairLoop _ hc hn he)=
      loopWinding (pairLoop (fun t : I => v (0+(t:ℝ))) (hv.comp (by fun_prop)) (fun t => hne _) (by simpa using hp 0)) := by
    apply same_map_winding
    intro t
    change phase (planarLoopVector F r θ₀ t) _=phase (v (0+(t:ℝ))) _
    congr 1
    exact (h0 t).symm
  have hr : loopWinding (pairLoop _ hc' hn' he')=
      loopWinding (pairLoop (fun t : I => v (b+(t:ℝ))) (hv.comp (by fun_prop)) (fun t => hne _) (by simpa using hp b)) := by
    apply same_map_winding
    intro t
    change phase (planarLoopVector F r θ₁ t) _=phase (v (b+(t:ℝ))) _
    congr 1
    exact (h1 t).symm
  exact hr.trans (H.symm.trans hl.symm)

end
end MultiplicationBudget.ARealIndexLocal
