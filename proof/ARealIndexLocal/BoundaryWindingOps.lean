module

public import ARealIndexLocal.PhaseGeometry

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def rotatedVector (θ₀ : ℝ) (v : I → ℝ × ℝ) (t : I) :=
  rotatePair (θ₀+2*Real.pi*(t:ℝ)) (v t)

theorem rotatedVector_cont (θ₀ : ℝ) (v : I → ℝ × ℝ) (hc : Continuous v) :
    Continuous (rotatedVector θ₀ v) := by unfold rotatedVector rotatePair; fun_prop

theorem rotatedVector_ne (θ₀ : ℝ) (v : I → ℝ × ℝ) (hn : ∀ t,v t≠0) (t : I) :
    rotatedVector θ₀ v t≠0 := rotate_nonzero _ _ (hn t)

theorem rotatedVector_closed (θ₀ : ℝ) (v : I → ℝ × ℝ) (he : v 1=v 0) :
    rotatedVector θ₀ v 1=rotatedVector θ₀ v 0 := by
  unfold rotatedVector rotatePair
  change (Real.cos (θ₀+2*Real.pi*1)*(v 1).1-Real.sin (θ₀+2*Real.pi*1)*(v 1).2,
    Real.sin (θ₀+2*Real.pi*1)*(v 1).1+Real.cos (θ₀+2*Real.pi*1)*(v 1).2)=
    (Real.cos (θ₀+2*Real.pi*0)*(v 0).1-Real.sin (θ₀+2*Real.pi*0)*(v 0).2,
    Real.sin (θ₀+2*Real.pi*0)*(v 0).1+Real.cos (θ₀+2*Real.pi*0)*(v 0).2)
  rw [he,mul_one,mul_zero,add_zero,Real.cos_add_two_pi,Real.sin_add_two_pi]

def rotatedLoop (θ₀ : ℝ) (v : I → ℝ × ℝ) (hc : Continuous v) (hn : ∀ t,v t≠0) (he : v 1=v 0) :=
  pairLoop (rotatedVector θ₀ v) (rotatedVector_cont θ₀ v hc)
    (rotatedVector_ne θ₀ v hn) (rotatedVector_closed θ₀ v he)

theorem winding_rotate (θ₀ : ℝ) (v : I → ℝ × ℝ) (hc : Continuous v) (hn : ∀ t,v t≠0) (he : v 1=v 0) :
    loopWinding (rotatedLoop θ₀ v hc hn he)=loopWinding (pairLoop v hc hn he)+1 := by
  obtain ⟨α,hα⟩ := lift_exists (pairLoop v hc hn he)
  let β : C(I,ℝ) := ⟨fun t => θ₀+2*Real.pi*(t:ℝ)+α t,by fun_prop⟩
  have hb : ((↑) : ℝ → AddCircle (2*Real.pi)) ∘ β=rotatedLoop θ₀ v hc hn he := by
    funext t
    change ((θ₀+2*Real.pi*(t:ℝ)+α t : ℝ) : AddCircle (2*Real.pi)) =
      phase (rotatePair (θ₀+2*Real.pi*(t:ℝ)) (v t)) (rotate_nonzero _ _ (hn t))
    rw [phase_rotate _ _ (hn t),AddCircle.coe_add,show (α t : AddCircle (2*Real.pi))=phase (v t) (hn t) from congrFun hα t]
  have H := AddCircle.windingNumber_eq_div (rotatedLoop θ₀ v hc hn he) β hb
  have H' := AddCircle.windingNumber_eq_div (pairLoop v hc hn he) α hα
  have heq : (β 1-β 0)/(2*Real.pi)=(α 1-α 0)/(2*Real.pi)+1 := by
    change (θ₀+2*Real.pi*1+α 1-(θ₀+2*Real.pi*0+α 0))/(2*Real.pi)=_
    field_simp
    ring
  have hfin : (loopWinding (rotatedLoop θ₀ v hc hn he) : ℝ)=(loopWinding (pairLoop v hc hn he) : ℝ)+1 :=
    H.trans (heq.trans (congrArg (fun x : ℝ => x+1) H'.symm))
  exact_mod_cast hfin

theorem reflect_cont (v : I → ℝ × ℝ) (hc : Continuous v) :
    Continuous (fun t => reflectPair (v t)) := by unfold reflectPair; fun_prop

def reflectedLoop (v : I → ℝ × ℝ) (hc : Continuous v) (hn : ∀ t,v t≠0) (he : v 1=v 0) :=
  pairLoop (fun t => reflectPair (v t)) (reflect_cont v hc)
    (fun t => reflect_nonzero _ (hn t)) (congrArg reflectPair he)

theorem winding_reflect (v : I → ℝ × ℝ) (hc : Continuous v) (hn : ∀ t,v t≠0) (he : v 1=v 0) :
    loopWinding (reflectedLoop v hc hn he) = -loopWinding (pairLoop v hc hn he) := by
  obtain ⟨α,hα⟩ := lift_exists (pairLoop v hc hn he)
  let β : C(I,ℝ) := ⟨fun t => Real.pi-α t,by fun_prop⟩
  have hb : ((↑) : ℝ → AddCircle (2*Real.pi)) ∘ β=reflectedLoop v hc hn he := by
    funext t
    change ((Real.pi-α t : ℝ) : AddCircle (2*Real.pi)) = phase (reflectPair (v t)) _
    rw [phase_reflect _ (hn t),AddCircle.coe_sub,show (α t : AddCircle (2*Real.pi))=phase (v t) (hn t) from congrFun hα t]
  have H := AddCircle.windingNumber_eq_div (reflectedLoop v hc hn he) β hb
  have H' := AddCircle.windingNumber_eq_div (pairLoop v hc hn he) α hα
  have heq : (β 1-β 0)/(2*Real.pi)=-( (α 1-α 0)/(2*Real.pi)) := by
    change (Real.pi-α 1-(Real.pi-α 0))/(2*Real.pi)=_
    ring
  have hfin : (loopWinding (reflectedLoop v hc hn he):ℝ)=-(loopWinding (pairLoop v hc hn he):ℝ) :=
    H.trans (heq.trans (congrArg Neg.neg H'.symm))
  exact_mod_cast hfin

end
end MultiplicationBudget.ARealIndexLocal
