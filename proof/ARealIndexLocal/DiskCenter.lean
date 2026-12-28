module

public import ARealIndexLocal.AnnularSum

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Filter Topology unitInterval
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem norm_le_rad2 (p : ℝ × ℝ) : ‖p‖≤rad2 p := by
  have hsq := rad2_sq p
  have hn : 0≤rad2 p := Real.sqrt_nonneg _
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨abs_le.2 ⟨by nlinarith [sq_nonneg p.2],by nlinarith [sq_nonneg p.2]⟩,
    abs_le.2 ⟨by nlinarith [sq_nonneg p.1],by nlinarith [sq_nonneg p.1]⟩⟩

theorem finite_center_isolation (Z : Set (ℝ × ℝ)) (hZ : Z.Finite) :
    ∃ δ>0, ∀ p∈Z, rad2 p<δ → p=0 := by
  let S := Z \ {0}
  have hS : S.Finite := hZ.subset (fun p hp => hp.1)
  have h0 : (0:ℝ × ℝ)∉S := by simp [S]
  have ho : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp (ho.mem_nhds h0)
  refine ⟨δ,hδ,fun p hp hrad => ?_⟩
  by_contra hne
  have hh : p∈Sᶜ := H (by rw [dist_zero_right]; exact (norm_le_rad2 p).trans_lt hrad)
  exact hh ⟨hp,by simpa using hne⟩

theorem constant_pair_winding (v : ℝ × ℝ) (hn : v≠0) :
    loopWinding (pairLoop (fun _ : I => v) continuous_const (fun _ => hn) rfl)=0 := by
  let γ := pairLoop (fun _ : I => v) continuous_const (fun _ => hn) rfl
  obtain ⟨α,hα⟩ := lift_exists γ
  let β : C(I,ℝ) := ⟨fun _ => α 0,continuous_const⟩
  have hβ : ((↑):ℝ → AddCircle (2*Real.pi)) ∘ β=γ := by
    funext t
    exact congrFun hα 0
  have H : (loopWinding γ:ℝ)=(β 1-β 0)/(2*Real.pi) := AddCircle.windingNumber_eq_div γ β hβ
  change (loopWinding γ:ℝ)=(α 0-α 0)/(2*Real.pi) at H
  rw [sub_self,zero_div] at H
  exact_mod_cast H

theorem disk_inner_fill (F : (ℝ × ℝ) → ℝ) (r θ : ℝ) (hr : 0<r)
    (hsm : ∀ p, ContDiffAt ℝ 2 F p)
    (hn : ∀ p, rad2 p≤r → planeField F p≠0) :
    ∃ (hc : Continuous (planarLoopVector F r θ)) (h : ∀ t, planarLoopVector F r θ t≠0)
      (he : planarLoopVector F r θ 1=planarLoopVector F r θ 0),
      loopWinding (pairLoop _ hc h he)=0 := by
  let W := planeField F
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun p => planeField_contAt _ _ (hsm p)
  let V : I × I → ℝ × ℝ := fun q => W (polar ((q.1:ℝ)*r) (θ+2*Real.pi*(q.2:ℝ)))
  have hc : Continuous V := hW.comp (by unfold polar; fun_prop)
  have hV (q : I × I) : V q≠0 := by
    apply hn
    rw [polar_rad _ _ (mul_nonneg q.1.property.1 hr.le)]
    simpa using mul_le_mul_of_nonneg_right q.1.property.2 hr.le
  have h₁ (s : I) : V (s,1)=V (s,0) := by
    change W (polar ((s:ℝ)*r) (θ+2*Real.pi*1))=W (polar ((s:ℝ)*r) (θ+2*Real.pi*0))
    simp only [mul_one,mul_zero,add_zero]
    rw [polar_periodic]
  let w := planarLoopVector F r θ
  have h0 : W 0≠0 := hn _ (by simp [rad2,hr.le])
  have h₀ (t : I) : V (0,t)=W 0 := by unfold V polar; simp; rfl
  have h₁' (t : I) : V (1,t)=w t := by simp [V,w,W,planarLoopVector]
  have hw : Continuous w := hW.comp (by unfold polar; fun_prop)
  have hwn (t : I) : w t≠0 := fun hz=>hV (1,t) ((h₁' t).trans hz)
  have hwe : w 1=w 0 := (h₁' 1).symm.trans ((h₁ 1).trans (h₁' 0))
  have H := phase_homotopy V hc hV h₁ (fun _ => W 0) w continuous_const hw (fun _=>h0) hwn rfl hwe h₀ h₁'
  exact ⟨hw,hwn,hwe,H.symm.trans (constant_pair_winding _ h0)⟩

/-- If the origin is itself a zero, its small circle winding is the actual
    local index, not zero. The arbitrary cut uses the already certified
    free-loop cut change. -/
theorem disk_inner_center (F : (ℝ × ℝ) → ℝ) (k : ℤ)
    (hsm : ∀ p, ContDiffAt ℝ 2 F p)
    (hwind : ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ →
      ∃ (hc : Continuous (localMapVector (planeField F) 0 r))
        (hn : ∀ t, localMapVector (planeField F) 0 r t≠0),
        loopWinding (pairLoop _ hc hn (localMapVector_closed _ 0 r))=k) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ → ∀ θ : ℝ,
      ∃ (hc : Continuous (planarLoopVector F r θ)) (hn : ∀ t, planarLoopVector F r θ t≠0)
        (he : planarLoopVector F r θ 1=planarLoopVector F r θ 0),
        loopWinding (pairLoop _ hc hn he)=k := by
  obtain ⟨δ,hδ,H⟩ := hwind
  refine ⟨δ,hδ,?_⟩
  intro r hr hlt θ
  obtain ⟨hc,hn,hw⟩ := H r hr hlt
  have heq : localMapVector (planeField F) 0 r=planarLoopVector F r 0 := by
    funext t; simp [localMapVector,planarLoopVector,local_circle_eq]
  have hc₀ : Continuous (planarLoopVector F r 0) := heq ▸ hc
  have hn₀ : ∀ t, planarLoopVector F r 0 t≠0 := heq ▸ hn
  have he₀ : planarLoopVector F r 0 1=planarLoopVector F r 0 0 := heq ▸ localMapVector_closed _ 0 r
  have hw₀ : loopWinding (pairLoop _ hc₀ hn₀ he₀)=k := by
    have he : loopWinding (pairLoop _ hc₀ hn₀ he₀)=
        loopWinding (pairLoop _ hc hn (localMapVector_closed _ 0 r)) := by
      apply same_map_winding
      intro t
      change phase (planarLoopVector F r 0 t) _=phase (localMapVector (planeField F) 0 r t) _
      exact phase_eq_of_eq (congrFun heq t).symm _ _
    exact he.trans hw
  obtain ⟨hc',hn',he',hw'⟩ := planarLoop_change_cut F r 0 θ (fun a=>hsm _) hc₀ hn₀ he₀
  exact ⟨hc',hn',he',hw'.trans hw₀⟩

end
end MultiplicationBudget.ARealIndexLocal
