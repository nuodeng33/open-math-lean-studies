module

public import ARealIndexLocal.BoundaryCut

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set
open MultiplicationBudget.AEndWinding
open MultiplicationBudget.ARealIndex.Sphere
open MultiplicationBudget.AQuadric
noncomputable section

theorem reverse_winding {p : ℝ} [Fact (0<p)] {x : AddCircle p} (γ : Path x x) :
    loopWinding γ.symm = -loopWinding γ := by
  obtain ⟨α,hα⟩ := lift_exists γ
  let β : C(I,ℝ) := ⟨α ∘ unitInterval.symm,α.continuous.comp continuous_symm⟩
  have hβ : ((↑):ℝ → AddCircle p) ∘ β=γ.symm := by
    funext t
    exact congrFun hα (unitInterval.symm t)
  have h1 : (loopWinding γ:ℝ)=(α 1-α 0)/p := AddCircle.windingNumber_eq_div γ α hα
  have h2 : (loopWinding γ.symm:ℝ)=(β 1-β 0)/p := AddCircle.windingNumber_eq_div γ.symm β hβ
  change (loopWinding γ.symm:ℝ)=(α (unitInterval.symm 1)-α (unitInterval.symm 0))/p at h2
  rw [unitInterval.symm_one,unitInterval.symm_zero] at h2
  have h : (loopWinding γ.symm:ℝ)=-(loopWinding γ:ℝ) := by rw [h1,h2]; ring
  exact_mod_cast h

local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable (d : Input ℝ)

/-- Same actual true sphere radius, one actual planar annulus, common cut.
    Inner boundary clockwise and outer counterclockwise. This is boundary winding,
    not yet a sum of local stationary indices. -/
theorem ring_boundary_total (h : d.General) (hη : 0<eta d) :
    ∃ R₀ : ℝ, 0<R₀ ∧ ∀ R>R₀, ∀ θ : ℝ,
      ∃ m : ℝ, 0<m+endX d (-1) R ∧ m+endX d (-1) R<m+endX d 1 R ∧
        ∃ (hcpos : Continuous (planarLoopVector (ringPotential d m) (m+endX d 1 R) θ))
          (hnpos : ∀ t, planarLoopVector (ringPotential d m) (m+endX d 1 R) θ t≠0)
          (hepos : planarLoopVector (ringPotential d m) (m+endX d 1 R) θ 1=
            planarLoopVector (ringPotential d m) (m+endX d 1 R) θ 0)
          (hcneg : Continuous (planarLoopVector (ringPotential d m) (m+endX d (-1) R) θ))
          (hnneg : ∀ t, planarLoopVector (ringPotential d m) (m+endX d (-1) R) θ t≠0)
          (heneg : planarLoopVector (ringPotential d m) (m+endX d (-1) R) θ 1=
            planarLoopVector (ringPotential d m) (m+endX d (-1) R) θ 0),
          loopWinding (pairLoop _ hcpos hnpos hepos) = -1 ∧
          loopWinding (pairLoop _ hcneg hnneg heneg).symm = -3 ∧
          loopWinding (pairLoop _ hcpos hnpos hepos) + loopWinding (pairLoop _ hcneg hnneg heneg).symm = -4 := by
  obtain ⟨θ₁,R₁,hR₁,H₁⟩ := ring_absolute_winding d h hη 1 (by norm_num)
  obtain ⟨θ₂,R₂,hR₂,H₂⟩ := ring_absolute_winding d h hη (-1) (by norm_num)
  refine ⟨max R₁ R₂, hR₁.trans_le (le_max_left _ _),?_⟩
  intro R hR θ
  obtain ⟨_,hb₁,Hpos⟩ := H₁ R ((le_max_left _ _).trans_lt hR)
  obtain ⟨_,_,Hneg⟩ := H₂ R ((le_max_right _ _).trans_lt hR)
  let q := Real.sqrt ((R^2-eta d)/2)
  have hq : 0<q := Real.sqrt_pos.mpr (by linarith [le_abs_self (eta d)])
  let m := 1+q
  have hmneg : 0<m+endX d (-1) R := by
    change 0<1+q+(-1)*q
    linarith
  have hlt : m+endX d (-1) R<m+endX d 1 R := by
    change 1+q+(-1)*q<1+q+1*q
    linarith
  have hmpos := hmneg.trans hlt
  obtain ⟨hc₁,hn₁,he₁,hw₁⟩ := Hpos m hmpos
  obtain ⟨hc₂,hn₂,he₂,hw₂⟩ := Hneg m hmneg
  have hsm₁ (a : ℝ) : ContDiffAt ℝ 2 (ringPotential d m) (polar (m+endX d 1 R) a) :=
    ringPotential_smooth d m hη _ (by rw [polar_rad _ _ hmpos.le]; exact hmpos)
  have hsm₂ (a : ℝ) : ContDiffAt ℝ 2 (ringPotential d m) (polar (m+endX d (-1) R) a) :=
    ringPotential_smooth d m hη _ (by rw [polar_rad _ _ hmneg.le]; exact hmneg)
  obtain ⟨hcpos,hnpos,hepos,hwpos⟩ := planarLoop_change_cut _ _ θ₁ θ hsm₁ hc₁ hn₁ he₁
  obtain ⟨hcneg,hnneg,heneg,hwneg⟩ := planarLoop_change_cut _ _ θ₂ θ hsm₂ hc₂ hn₂ he₂
  have Hpos := hwpos.trans hw₁
  have Hneg := hwneg.trans hw₂
  norm_num at Hpos Hneg
  refine ⟨m,hmneg,hlt,hcpos,hnpos,hepos,hcneg,hnneg,heneg,Hpos,?_⟩
  rw [reverse_winding,Hneg,Hpos]
  norm_num

end
end MultiplicationBudget.ARealIndexLocal
