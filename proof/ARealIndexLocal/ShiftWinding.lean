module

public import ARealIndexLocal.DirectionPhase
public import ARealIndexLocal.FreeWinding

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

/-- A genuinely periodic globally nonzero planar loop can be cut at any seam. -/
theorem pairLoop_shift (v : ℝ → ℝ × ℝ) (hc : Continuous v)
    (hn : ∀ t, v t≠0) (hp : Function.Periodic v 1) (a b : ℝ) :
    loopWinding (pairLoop (fun t : I => v (a+(t:ℝ)))
      (hc.comp (by fun_prop)) (fun t => hn _) (by simpa using hp a)) =
    loopWinding (pairLoop (fun t : I => v (b+(t:ℝ)))
      (hc.comp (by fun_prop)) (fun t => hn _) (by simpa using hp b)) := by
  let V : I × I → ℝ × ℝ := fun p => v (a+(b-a)*(p.1:ℝ)+(p.2:ℝ))
  have hV : Continuous V := by unfold V; exact hc.comp (by fun_prop)
  have hVn : ∀ p, V p≠0 := fun p => hn _
  let H : C(I × I, AddCircle (2*Real.pi)) :=
    ⟨fun p => phase (V p) (hVn p),phase_cont V hV hVn⟩
  have hH (s : I) : H (s,1)=H (s,0) := by
    change phase (V (s,1)) _=phase (V (s,0)) _
    congr 1
    simpa [V] using hp (a+(b-a)*(s:ℝ))
  have h0 : ∀ t : I, V (0,t)=v (a+(t:ℝ)) := by intro t; simp [V]
  have h1 : ∀ t : I, V (1,t)=v (b+(t:ℝ)) := by
    intro t
    unfold V
    congr 1
    simp
  have hleft :
    loopWinding (pairLoop (fun t : I => v (a+(t:ℝ)))
      (hc.comp (by fun_prop)) (fun t => hn _) (by simpa using hp a)) =
      loopWinding (loopSlice H hH 0) := by
    apply same_map_winding
    intro t
    change phase (v (a+(t:ℝ))) _=phase (V (0,t)) _
    congr 1
    exact (h0 t).symm
  have hright :
    loopWinding (pairLoop (fun t : I => v (b+(t:ℝ)))
      (hc.comp (by fun_prop)) (fun t => hn _) (by simpa using hp b)) =
      loopWinding (loopSlice H hH 1) := by
    apply same_map_winding
    intro t
    change phase (v (b+(t:ℝ))) _=phase (V (1,t)) _
    congr 1
    exact (h1 t).symm
  exact hleft.trans ((free_loop_winding H hH 0 1).trans hright.symm)

end
end MultiplicationBudget.ARealIndexLocal
