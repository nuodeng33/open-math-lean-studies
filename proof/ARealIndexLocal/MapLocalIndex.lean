module

public import ARealIndexLocal.ActualLocal

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def localMapVector (W : (ℝ × ℝ) → ℝ × ℝ) (x : ℝ × ℝ) (r : ℝ) (t : I) :=
  W (x+scaledCircle r t)

theorem localMapVector_closed (W : (ℝ × ℝ) → ℝ × ℝ) (x : ℝ × ℝ) (r : ℝ) :
    localMapVector W x r 1=localMapVector W x r 0 := by unfold localMapVector; rw [scaledCircle_closed]

theorem localMapVector_cont (W : (ℝ × ℝ) → ℝ × ℝ) (x : ℝ × ℝ) (r ρ : ℝ) (hr : 0<r) (hrρ : r<ρ)
    (h : ∀ q, ‖q-x‖<ρ → ContinuousAt W q) : Continuous (localMapVector W x r) := by
  let p : I → ℝ × ℝ := fun t => x+scaledCircle r t
  have hp : Continuous p := continuous_const.add (scaledCircle_cont r)
  apply continuous_iff_continuousAt.mpr
  intro t
  have hnear : ‖p t-x‖<ρ := by
    simpa only [p,add_sub_cancel_left] using (scaledCircle_norm r hr t).trans_lt hrρ
  change ContinuousAt (W ∘ p) t
  exact (h (p t) hnear).comp hp.continuousAt

/-- Exact planar local index of a differentiable non-singular zero, no global
    Poincaré-Hopf theorem assumed. -/
theorem local_map_winding (W : (ℝ × ℝ) → ℝ × ℝ) (x : ℝ × ℝ)
    (a b c d : ℝ) (hD : det2 a b c d≠0)
    (h0 : W x=0) (hder : HasFDerivAt W (lin2 a b c d) x)
    (ρ : ℝ) (hρ : 0<ρ) (hcont : ∀ q, ‖q-x‖<ρ → ContinuousAt W q) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ →
      ∃ (hc : Continuous (localMapVector W x r))
        (hn : ∀ t, localMapVector W x r t≠0),
        loopWinding (pairLoop (localMapVector W x r) hc hn (localMapVector_closed W x r)) =
          (if 0<det2 a b c d then 1 else -1) := by
  obtain ⟨ε,hε,H⟩ := linearization_homotopy_nonzero W x
    (lin2 a b c d) (inv2 a b c d) (inv2_left a b c d hD) h0 hder
  refine ⟨min ε ρ,lt_min hε hρ,?_⟩
  intro r hr hrδ
  have hr₁ := (lt_min_iff.mp hrδ).1
  have hr₂ := (lt_min_iff.mp hrδ).2
  let v := fun t => lin2 a b c d (scaledCircle r t)
  let w := localMapVector W x r
  let V : I × I → ℝ × ℝ := fun p => (1-(p.1:ℝ)) • v p.2+(p.1:ℝ) • w p.2
  have hvc : Continuous v := (lin2 a b c d).continuous.comp (scaledCircle_cont r)
  have hwc : Continuous w := localMapVector_cont W x r ρ hr hr₂ hcont
  have hc : Continuous V := by
    exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (hvc.comp continuous_snd)).add ((continuous_subtypeVal.comp continuous_fst).smul
      (hwc.comp continuous_snd))
  have hn (p : I × I) : V p≠0 := by
    change (1-(p.1:ℝ)) • lin2 a b c d (scaledCircle r p.2)+(p.1:ℝ) • W (x+scaledCircle r p.2)≠0
    rw [←straight_line_form]
    exact H _ (scaledCircle_ne r hr _) ((scaledCircle_norm r hr _).trans_lt hr₁) _ p.1.property
  have hve : v 1=v 0 := congrArg (lin2 a b c d) (scaledCircle_closed r)
  have hwe : w 1=w 0 := localMapVector_closed W x r
  have he (s : I) : V (s,1)=V (s,0) := by
    change (1-(s:ℝ)) • v 1+(s:ℝ) • w 1=(1-(s:ℝ)) • v 0+(s:ℝ) • w 0
    rw [hve,hwe]
  have h₀ (t : I) : V (0,t)=v t := by
    change (1-(0:ℝ)) • v t+(0:ℝ) • w t=v t
    simp
  have h₁ (t : I) : V (1,t)=w t := by
    change (1-(1:ℝ)) • v t+(1:ℝ) • w t=w t
    simp
  have hvn (t : I) : v t≠0 := fun hz => hn (0,t) ((h₀ t).trans hz)
  have hwn (t : I) : w t≠0 := fun hz => hn (1,t) ((h₁ t).trans hz)
  refine ⟨hwc,hwn,?_⟩
  have hh := phase_homotopy V hc hn he v w hvc hwc hvn hwn hve hwe h₀ h₁
  obtain ⟨hc',hn',he',hwind⟩ := scaled_linear_winding a b c d r hr hD
  exact hh.symm.trans hwind
end
end MultiplicationBudget.ARealIndexLocal
