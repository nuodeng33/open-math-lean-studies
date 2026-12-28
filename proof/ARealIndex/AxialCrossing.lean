module

public import ARealIndex.LocalCrossing
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open AQuadric Set
noncomputable section

-- In the actual coordinate x, both crossing slope and tangential component scale by t².
theorem radial_slope (f H : ℝ → ℝ → ℝ) (t y : ℝ) (ht : t ≠ 0)
    (hH : Differentiable ℝ (H t))
    (h : ∀ y, radial f (t*y) (t^3) = t^3*H t y) :
    dx (radial f) (t*y) (t^3) = t^2*dz H t y := by
  have heq : (fun x => radial f x (t^3)) = fun x => t^3*H t (x/t) := by
    funext x
    have HH := h (x/t)
    rw [show t*(x/t)=x by field_simp] at HH
    exact HH
  unfold dx
  rw [heq]
  have htdiv : HasDerivAt (fun x : ℝ => x/t) (1/t) (t*y) := by
    exact (hasDerivAt_id (t*y)).div_const t
  have hy : (t*y)/t=y := by field_simp
  -- The composition is evaluated exactly at y, not at an unconstrained quotient.
  have HD' : HasDerivAt (fun x => H t (x/t)) (dz H t y*(1/t)) (t*y) := by
    have hd := (hH ((t*y)/t)).hasDerivAt
    have hh := hd.comp (t*y) htdiv
    simpa [Function.comp_def,hy,dz] using hh
  rw [(HD'.const_mul (t^3)).deriv]
  field_simp

variable (d : Input ℝ)

theorem local_axial_crossings (h : d.General) :
    (∃ y₀ ε δ : ℝ, y₀ ≠ 0 ∧ 0 < ε ∧ 0 < δ ∧
      ∀ t, t ≠ 0 → |t| < δ →
        (∃! y : ℝ, y ∈ Icc (y₀-ε) (y₀+ε) ∧ radial (chartU d) (t*y) (t^3)=0) ∧
        ∀ y ∈ Icc (y₀-ε) (y₀+ε),
          0 < d.q * dx (radial (chartU d)) (t*y) (t^3) ∧
          0 < d.q * dx (chartU d) (t*y) (t^3)) ∧
    (∃ y₀ ε δ : ℝ, y₀ ≠ 0 ∧ 0 < ε ∧ 0 < δ ∧
      ∀ t, t ≠ 0 → |t| < δ →
        (∃! y : ℝ, y ∈ Icc (y₀-ε) (y₀+ε) ∧ radial (chartW d) (t*y) (t^3)=0) ∧
        ∀ y ∈ Icc (y₀-ε) (y₀+ε),
          0 < d.p * dx (radial (chartW d)) (t*y) (t^3) ∧
          0 < d.p * dx (chartW d) (t*y) (t^3)) := by
  have Haxis : d.axis ≠ 0 := mul_ne_zero h.k h.axis
  constructor
  · have hJ := (smooth_partials _ (smooth_scaledU d)).2.continuous
    obtain ⟨y₀,ε,δ,hy₀,_,hε,hδ,H⟩ := local_crossing _ _ d.q d.axis h.q Haxis
      (smooth_radialU d) hJ (radial_zero_U d) (derivative_zero_U d)
    refine ⟨y₀,ε,δ,hy₀,hε,hδ,?_⟩
    intro t ht htd
    obtain ⟨Hroot,Hsign⟩ := H t htd
    have hs (y : ℝ) := (radial_scale_U d t y ht).1
    have hzs (y : ℝ) : radial (chartU d) (t*y) (t^3) = 0 ↔
        radialScaled (scaledU d) t y = 0 := by rw [hs]; simp [ht]
    refine ⟨?_,?_⟩
    · simpa only [hzs] using Hroot
    · intro y hy
      have hdiff : Differentiable ℝ (radialScaled (scaledU d) t) := by
        intro x
        have hp : DifferentiableAt ℝ (fun x : ℝ => (t,x)) x := by fun_prop
        exact ((smooth_radialU d).differentiable (by norm_num) (t,x)).comp x hp
      rw [radial_slope _ _ t y ht hdiff hs,(radial_scale_U d t y ht).2]
      obtain ⟨Ha,Hb⟩ := Hsign y hy
      constructor
      · calc
          0 < t^2*(d.q*dz (radialScaled (scaledU d)) t y) := mul_pos (sq_pos_of_ne_zero ht) Ha
          _ = _ := by ring
      · calc
          0 < t^2*(d.q*dz (scaledU d) t y) := mul_pos (sq_pos_of_ne_zero ht) Hb
          _ = _ := by ring
  · have hJ := (smooth_partials _ (smooth_scaledW d)).2.continuous
    obtain ⟨y₀,ε,δ,hy₀,_,hε,hδ,H⟩ := local_crossing _ _ d.p d.κ h.p h.k
      (smooth_radialW d) hJ (radial_zero_W d) (derivative_zero_W d)
    refine ⟨y₀,ε,δ,hy₀,hε,hδ,?_⟩
    intro t ht htd
    obtain ⟨Hroot,Hsign⟩ := H t htd
    have hs (y : ℝ) := (radial_scale_W d t y ht).1
    have hzs (y : ℝ) : radial (chartW d) (t*y) (t^3) = 0 ↔
        radialScaled (scaledW d) t y = 0 := by rw [hs]; simp [ht]
    refine ⟨?_,?_⟩
    · simpa only [hzs] using Hroot
    · intro y hy
      have hdiff : Differentiable ℝ (radialScaled (scaledW d) t) := by
        intro x
        have hp : DifferentiableAt ℝ (fun x : ℝ => (t,x)) x := by fun_prop
        exact ((smooth_radialW d).differentiable (by norm_num) (t,x)).comp x hp
      rw [radial_slope _ _ t y ht hdiff hs,(radial_scale_W d t y ht).2]
      obtain ⟨Ha,Hb⟩ := Hsign y hy
      constructor
      · calc
          0 < t^2*(d.p*dz (radialScaled (scaledW d)) t y) := mul_pos (sq_pos_of_ne_zero ht) Ha
          _ = _ := by ring
      · calc
          0 < t^2*(d.p*dz (scaledW d) t y) := mul_pos (sq_pos_of_ne_zero ht) Hb
          _ = _ := by ring

end
end MultiplicationBudget.ARealIndex
