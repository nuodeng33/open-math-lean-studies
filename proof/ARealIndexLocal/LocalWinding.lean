module

public import ARealIndexLocal.LocalDirection
public import ARealIndexLocal.FreeWinding

@[expose] public section

namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section

local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem phase_homotopy (V : I × I → ℝ × ℝ) (hc : Continuous V)
    (hn : ∀ p, V p ≠ 0) (he : ∀ s : I, V (s,1)=V (s,0))
    (v w : I → ℝ × ℝ) (hv : Continuous v) (hw : Continuous w)
    (hvn : ∀ t, v t≠0) (hwn : ∀ t, w t≠0) (hvc : v 1=v 0) (hwc : w 1=w 0)
    (h₀ : ∀ t, V (0,t)=v t) (h₁ : ∀ t, V (1,t)=w t) :
    loopWinding (pairLoop v hv hvn hvc)=loopWinding (pairLoop w hw hwn hwc) := by
  let H : C(I × I, AddCircle (2*Real.pi)) := ⟨fun p => phase (V p) (hn p),phase_cont V hc hn⟩
  have hc' (s : I) : H (s,1)=H (s,0) := by
    change phase (V (s,1)) (hn (s,1))=phase (V (s,0)) (hn (s,0))
    congr 1
    exact he s
  have h₂ : loopWinding (pairLoop v hv hvn hvc)=loopWinding (loopSlice H hc' 0) := by
    apply same_map_winding
    intro t
    change phase (v t) (hvn t)=phase (V (0,t)) (hn (0,t))
    congr 1
    exact (h₀ t).symm
  have h₃ : loopWinding (loopSlice H hc' 1)=loopWinding (pairLoop w hw hwn hwc) := by
    apply same_map_winding
    intro t
    change phase (V (1,t)) (hn (1,t))=phase (w t) (hwn t)
    congr 1
    exact h₁ t
  exact h₂.trans ((free_loop_winding H hc' 0 1).trans h₃)

def linearVector (a b c d : ℝ) (t : I) : ℝ × ℝ := lin2 a b c d (circleVector t)

theorem linearVector_cont (a b c d : ℝ) : Continuous (linearVector a b c d) :=
  (lin2 a b c d).continuous.comp circleVector_cont

theorem linearVector_ne (a b c d : ℝ) (h : det2 a b c d≠0) (t : I) :
    linearVector a b c d t≠0 := by
  intro hz
  have H := inv2_left a b c d h (circleVector t)
  change lin2 a b c d (circleVector t)=0 at hz
  rw [hz,map_zero] at H
  exact circleVector_ne t H.symm

theorem linearVector_closed (a b c d : ℝ) : linearVector a b c d 1=linearVector a b c d 0 := by
  unfold linearVector
  rw [circleVector_closed]

def linearLoop (a b c d : ℝ) (h : det2 a b c d≠0) :=
  pairLoop (linearVector a b c d) (linearVector_cont _ _ _ _) (linearVector_ne _ _ _ _ h)
    (linearVector_closed _ _ _ _)

theorem linear_winding (a b c d : ℝ) (h : det2 a b c d≠0) :
    loopWinding (linearLoop a b c d h) = (if 0<det2 a b c d then 1 else -1) := by
  let V : I × I → ℝ × ℝ := fun p => deform a b c d (p.1:ℝ) (circleVector p.2)
  have hc : Continuous V := by
    have H : Continuous (fun p : I × I => ((p.1:ℝ),circleVector p.2)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (circleVector_cont.comp continuous_snd)
    change Continuous ((fun p : ℝ × (ℝ × ℝ) => deform a b c d p.1 p.2) ∘ (fun p : I × I => ((p.1:ℝ),circleVector p.2)))
    exact (deform_cont a b c d).comp H
  have hn (p : I × I) : V p≠0 :=
    deform_nonzero a b c d h _ p.1.property _ (circleVector_ne _)
  have he (s : I) : V (s,1)=V (s,0) := by
    change deform a b c d (s:ℝ) (circleVector 1)=deform a b c d (s:ℝ) (circleVector 0)
    rw [circleVector_closed]
  let w : I → ℝ × ℝ := fun t => V (1,t)
  have hw : Continuous w := hc.comp (by fun_prop)
  have hwn (t : I) : w t≠0 := hn (1,t)
  have hcl : w 1=w 0 := he 1
  have H := phase_homotopy V hc hn he (linearVector a b c d) w
    (linearVector_cont _ _ _ _) hw (linearVector_ne _ _ _ _ h) hwn (linearVector_closed _ _ _ _) hcl
    (fun t => deform_zero a b c d h (circleVector t)) (fun t => rfl)
  obtain ⟨φ,hφ⟩ := rotated_reflected_angle a b c d h
  let α : C(I,ℝ) := ⟨fun t => φ+orient a b c d*(2*Real.pi*(t:ℝ)),by fun_prop⟩
  have hα : ((↑) : ℝ → AddCircle (2*Real.pi)) ∘ α=pairLoop w hw hwn hcl := by
    funext t
    change (α t : AddCircle (2*Real.pi))=phase (w t) (hwn t)
    have heq : w t=(Real.cos (α t),Real.sin (α t)) := hφ t
    have hnn : ((Real.cos (α t),Real.sin (α t)) : ℝ × ℝ)≠0 := heq ▸ hwn t
    have hh : phase (w t) (hwn t)=phase (Real.cos (α t),Real.sin (α t)) hnn := by congr 1
    rw [hh,phase_of_trig]
  have hwinding : (loopWinding (pairLoop w hw hwn hcl) : ℝ)=(α 1-α 0)/(2*Real.pi) :=
    AddCircle.windingNumber_eq_div _ _ hα
  have hval : (α 1-α 0)/(2*Real.pi)=orient a b c d := by
    change (φ+orient a b c d*(2*Real.pi*(1:ℝ))-(φ+orient a b c d*(2*Real.pi*(0:ℝ))))/(2*Real.pi)=_
    field_simp
    ring
  rw [hval] at hwinding
  unfold linearLoop
  rw [H]
  by_cases hh : 0<det2 a b c d
  · rw [ite_eq_left hh]
    have HH : (loopWinding (pairLoop w hw hwn hcl) : ℝ)=1 := by simpa [orient,hh] using hwinding
    exact_mod_cast HH
  · rw [ite_eq_right hh]
    have HH : (loopWinding (pairLoop w hw hwn hcl) : ℝ)= -1 := by simpa [orient,hh] using hwinding
    exact_mod_cast HH

end
end MultiplicationBudget.ARealIndexLocal
