module

public import AEndWinding.TwoSeamWinding
public import ARealIndex.SphereEndResult

@[expose] public section
namespace MultiplicationBudget.AEndWinding
open Set Filter Topology unitInterval
open MultiplicationBudget.AQuadric MultiplicationBudget.ARealIndex
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable (d : Input ℝ)

def sphereA (sg z θ₀ r : ℝ) : ℝ := radial (sphereF d sg) (θ₀+2*Real.pi*r) z
def sphereB (sg z θ₀ r : ℝ) : ℝ := dx (sphereF d sg) (θ₀+2*Real.pi*r) z

lemma sphereA_cont (sg z θ₀ : ℝ) (hz : near d z) : Continuous (sphereA d sg z θ₀) :=
  (angle_components_cont d sg z hz).1.comp (by fun_prop)
lemma sphereB_cont (sg z θ₀ : ℝ) (hz : near d z) : Continuous (sphereB d sg z θ₀) :=
  (angle_components_cont d sg z hz).2.comp (by fun_prop)
lemma sphereA_closed (sg z θ₀ : ℝ) : sphereA d sg z θ₀ 1=sphereA d sg z θ₀ 0 := by
  simpa [sphereA] using radial_periodic d sg z θ₀
lemma sphereB_closed (sg z θ₀ : ℝ) : sphereB d sg z θ₀ 1=sphereB d sg z θ₀ 0 := by
  simpa [sphereB] using tangent_periodic d sg z θ₀

lemma sphereA_differentiable (sg z θ₀ r : ℝ) (hz : near d z) :
    DifferentiableAt ℝ (sphereA d sg z θ₀) r := by
  let θ := θ₀+2*Real.pi*r
  have H := smooth_radial_at _ (θ,z) (sphereF_smooth d sg (θ,z) hz)
  have hs : DifferentiableAt ℝ (fun u : ℝ => (u,z)) θ := by fun_prop
  have hd : DifferentiableAt ℝ (fun θ : ℝ => radial (sphereF d sg) θ z) θ := by
    change DifferentiableAt ℝ ((fun p : ℝ × ℝ => radial (sphereF d sg) p.1 p.2) ∘ (fun u : ℝ => (u,z))) θ
    exact (H.differentiableAt (by norm_num)).comp θ hs
  change DifferentiableAt ℝ ((fun θ : ℝ => radial (sphereF d sg) θ z) ∘ (fun u : ℝ => θ₀+2*Real.pi*u)) r
  exact hd.comp r (by fun_prop : DifferentiableAt ℝ (fun u : ℝ => θ₀+2*Real.pi*u) r)

lemma sphereA_deriv (sg z θ₀ r : ℝ) (hz : near d z) :
    deriv (sphereA d sg z θ₀) r = (2*Real.pi)*dx (radial (sphereF d sg)) (θ₀+2*Real.pi*r) z := by
  let θ := θ₀+2*Real.pi*r
  have H := smooth_radial_at _ (θ,z) (sphereF_smooth d sg (θ,z) hz)
  have hs : DifferentiableAt ℝ (fun u : ℝ => (u,z)) θ := by fun_prop
  have hd : DifferentiableAt ℝ (fun θ : ℝ => radial (sphereF d sg) θ z) θ := by
    change DifferentiableAt ℝ ((fun p : ℝ × ℝ => radial (sphereF d sg) p.1 p.2) ∘ (fun u : ℝ => (u,z))) θ
    exact (H.differentiableAt (by norm_num)).comp θ hs
  have hi : HasDerivAt (fun u : ℝ => θ₀+2*Real.pi*u) (2*Real.pi) r := by
    simpa using (((hasDerivAt_id r).const_mul (2*Real.pi)).const_add θ₀)
  have hder : HasDerivAt (fun v : ℝ => radial (sphereF d sg) v z)
      (deriv (fun v : ℝ => radial (sphereF d sg) v z) θ) (θ₀+2*Real.pi*r) :=
    hd.hasDerivAt
  have hh := hder.comp r hi
  change HasDerivAt (fun u => radial (sphereF d sg) (θ₀+2*Real.pi*u) z)
      (deriv (fun v => radial (sphereF d sg) v z) θ * (2*Real.pi)) r at hh
  change deriv (fun u => radial (sphereF d sg) (θ₀+2*Real.pi*u) z) r =
    (2*Real.pi)*deriv (fun v => radial (sphereF d sg) v z) θ
  exact hh.deriv.trans (mul_comm _ _)

theorem sphere_positive_scaled_winding (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ∃ θ₀ η : ℝ, 0<η ∧ ∀ z, z≠0 → |z|<η → (hz : near d z) →
      ∀ p q : ℝ, 0<p → 0<q →
        ∃ hne : ∀ r, (p*sphereA d sg z θ₀ r,q*sphereB d sg z θ₀ r)≠(0,0),
          loopWinding (directionLoop (fun r => p*sphereA d sg z θ₀ r)
            (fun r => q*sphereB d sg z θ₀ r) hne
            (continuous_const.mul (sphereA_cont d sg z θ₀ hz))
            (continuous_const.mul (sphereB_cont d sg z θ₀ hz))
            (congrArg (fun u : ℝ => p*u) (sphereA_closed d sg z θ₀))
            (congrArg (fun u : ℝ => q*u) (sphereB_closed d sg z θ₀))) = -2 := by
  obtain ⟨θ₀,η₁,hη₁,Hseam⟩ := fixed_seam d h sg hsg
  obtain ⟨η₂,hη₂,H⟩ := sphere_end_crossings d h sg hsg
  let η := min η₁ η₂
  refine ⟨θ₀,η,lt_min hη₁ hη₂,?_⟩
  intro z hz hsmall hnear p q hp hq
  have h₁ := hsmall.trans_le (min_le_left η₁ η₂)
  have h₂ := hsmall.trans_le (min_le_right η₁ η₂)
  obtain ⟨hcount,hsign⟩ := H z hz h₂ hnear
  let A := fun r => p*sphereA d sg z θ₀ r
  let B := fun r => q*sphereB d sg z θ₀ r
  have hprod (r : ℝ) (hr : A r=0) : 0<deriv A r*B r := by
    have hr' := (mul_eq_zero.mp hr).resolve_left hp.ne'
    have Hs := hsign (θ₀+2*Real.pi*r) hr'
    have hD := (sphereA_differentiable d sg z θ₀ r hnear).hasDerivAt.const_mul p
    change 0<deriv (fun r => p*sphereA d sg z θ₀ r) r*(q*sphereB d sg z θ₀ r)
    rw [hD.deriv,sphereA_deriv d sg z θ₀ r hnear,sphereB]
    convert mul_pos (mul_pos (mul_pos hp hq) (by positivity : 0<2*Real.pi)) Hs using 1
    ring
  have hne : ∀ r, (A r,B r)≠(0,0) := by
    intro r he
    have hh := hprod r (congrArg Prod.fst he)
    have hb : B r=0 := congrArg Prod.snd he
    rw [hb,mul_zero] at hh
    exact lt_irrefl _ hh
  refine ⟨hne,?_⟩
  have hseam : circleRad d sg (circlePoint θ₀) z≠0 := by
    rw [circle_angle_radial]
    exact (Hseam z h₁).1
  have hc := unit_circle_roots_to_period (fun v => circleRad d sg v z) θ₀ hseam
  have hc' : ({r : ℝ | r∈Ioo (0:ℝ) 1 ∧ A r=0}:Set ℝ).ncard=4 := by
    simpa only [anglePeriodPoint,circle_angle_radial,A,sphereA,mul_eq_zero,hp.ne',false_or] using hc.trans hcount
  have hA0 : A 0≠0 := by simpa [A,sphereA,hp.ne'] using (Hseam z h₁).1
  have hA1 : A 1≠0 := by simpa [A,sphereA,hp.ne'] using (Hseam z h₁).2
  obtain ⟨a,b,c,e,ha,hab,hbc,hce,he,roots⟩ := four_ordered_of_ncard A hc' hA0 hA1
  exact direction_winding_of_four_ordered A B hne (continuous_const.mul (sphereA_cont d sg z θ₀ hnear))
    (continuous_const.mul (sphereB_cont d sg z θ₀ hnear))
    (congrArg (fun u : ℝ => p*u) (sphereA_closed d sg z θ₀))
    (congrArg (fun u : ℝ => q*u) (sphereB_closed d sg z θ₀))
    a b c e ha hab hbc hce he roots
    (fun r _ hr => orientedCross_of_deriv_same_sign A r (B r) hr (hprod r hr))

end
end MultiplicationBudget.AEndWinding
