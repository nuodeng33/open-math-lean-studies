module

public import O5ExponentialRayleighNormalization

@[expose] public section

/-! The corrected Rayleigh energy uses the continuous finite quadratic
selection on the normalized residual. The branch derivative is valid
almost everywhere even when the active face is not locally constant. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]

/-- Localized finite-selection chain rule. It obtains the derivative on the
actual open tail by extending the selection constantly before its start.
Neither the path nor the face labels have to follow one fixed branch. -/
theorem ae_tail_halfRay_chain (A : F → E →L[ℝ] E)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric)
    (face : ℝ → F) (x v : ℝ → E) (energy : ℝ → ℝ) (T : ℝ)
    (hE : ContinuousOn energy (Ici T))
    (hsel : ∀ t ≥ T, energy t = ray (A (face t)) (x t)/2)
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t) :
    ∀ᵐ t : ℝ, T < t →
      HasDerivAt energy (inner ℝ (A (face t) (x t)) (v t)) t := by
  let fc (t : ℝ) := face (max t T)
  let xc (t : ℝ) := x (max t T)
  let vc (t : ℝ) := if T < t then v t else 0
  let Ec (t : ℝ) := energy (max t T)
  have hEc : Continuous Ec := hE.comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t T)
  have hxc : ∀ᵐ t : ℝ, HasDerivAt xc (vc t) t := by
    have hne : ∀ᵐ t : ℝ, t ≠ T := by
      simpa [ae_iff] using (measure_singleton T : volume ({T} : Set ℝ) = 0)
    filter_upwards [hder,hne] with t ht hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hh : xc =ᶠ[𝓝 t] (fun _ => x T) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        change x (max y T) = x T
        rw [max_eq_right hy.le]
      simpa only [vc, if_neg (not_lt_of_ge hlt.le)] using
        (hasDerivAt_const t (x T)).congr_of_eventuallyEq hh
    · have hh : xc =ᶠ[𝓝 t] x := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        change x (max y T) = x y
        rw [max_eq_left hy.le]
      simpa only [vc, if_pos hgt] using (ht hgt).congr_of_eventuallyEq hh
  have hg (i : F) : ∀ᵐ t : ℝ, DifferentiableAt ℝ (fun t => ray (A i) (xc t)/2) t :=
    hxc.mono fun t ht => (hasDerivAt_half_ray (A i) (hA i) ht).differentiableAt
  have hchain := MAIS.SelectionRelativeFlow.ae_hasDerivAt_finite_selection fc
    (fun i t => ray (A i) (xc t)/2) Ec hEc (fun t => hsel (max t T) (le_max_right _ _)) hg
  filter_upwards [hchain,hxc] with t ht hxt hT
  have hbranch := hasDerivAt_half_ray (A (fc t)) (hA (fc t)) hxt
  rw [hbranch.deriv] at ht
  have hh : energy =ᶠ[𝓝 t] Ec := by
    filter_upwards [Ioi_mem_nhds hT] with y hy
    change energy y = energy (max y T)
    rw [max_eq_left hy.le]
  simpa only [fc,xc,max_eq_left hT.le,vc,if_pos hT] using ht.congr_of_eventuallyEq hh

/-- The exact dissipation identity for the corrected Rayleigh energy on a
normalized residual trajectory. The log-radius and angular derivative
are obtained at the same live time without differentiating face labels. -/
theorem ae_corrected_energy_of_relative_linear (A : F → E →L[ℝ] E)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric)
    (face : ℝ → F) (u e : ℝ → E) (energy : ℝ → ℝ) (T b M K : ℝ)
    (hnz : ∀ t ≥ T, u t ≠ 0)
    (hE : ContinuousOn energy (Ici T))
    (hsel : ∀ t ≥ T, energy t = ray (A (face t)) (unit (u t))/2)
    (hM : 1 ≤ 2*M*b-(2*K)^2/2)
    (hder : ∀ᵐ t : ℝ, T < t →
        HasDerivAt u (A (face t) (u t)+e t) t ∧ ‖e t‖ ≤ K*Real.exp (-b*t)*‖u t‖) :
    let v := fun t => tangentVelocity (A (face t)) (u t) (e t)
    let q := fun t => A (face t) (unit (u t)) - ray (A (face t)) (unit (u t)) • unit (u t)
    let z := fun t => Real.exp (-b*t)
    let H := fun t => -energy t + M*(z t)^2
    ∀ᵐ t : ℝ, T < t →
      HasDerivAt (fun s => unit (u s)) (v t) t ∧
      HasDerivAt (fun s => Real.log ‖u s‖) (logRadiusVelocity (A (face t)) (u t) (e t)) t ∧
      HasDerivAt H (-inner ℝ (q t) (v t)-2*M*b*(z t)^2) t ∧
      ‖v t‖^2/2+(z t)^2 ≤ inner ℝ (q t) (v t)+2*M*b*(z t)^2 := by
  dsimp only
  let v := fun t => tangentVelocity (A (face t)) (u t) (e t)
  let q := fun t => A (face t) (unit (u t)) - ray (A (face t)) (unit (u t)) • unit (u t)
  let z := fun t => Real.exp (-b*t)
  have hd : ∀ᵐ t : ℝ, T < t →
       HasDerivAt (fun s => unit (u s)) (v t) t ∧
       HasDerivAt (fun s => Real.log ‖u s‖) (logRadiusVelocity (A (face t)) (u t) (e t)) t :=
    hder.mono (fun t ht hT => normalize_linear_velocity (A (face t)) (ht hT).1 (hnz t hT.le))
  have hc := ae_tail_halfRay_chain A hA face (fun s => unit (u s)) v energy T hE hsel
    (hd.mono fun _ ht hT => (ht hT).1)
  filter_upwards [hd,hc,hder] with t hdt hct hdert hT
  have hv := hdt hT
  have hΦ := hct hT
  have hu : ‖unit (u t)‖ = 1 := norm_unit (hnz t hT.le)
  have htan : inner ℝ (unit (u t)) (v t) = 0 := by
    rw [real_inner_comm]
    exact removeRadial_orthogonal hu _
  have hq : inner ℝ (q t) (v t) = inner ℝ (A (face t) (unit (u t))) (v t) := by
    simp only [q,inner_sub_left,real_inner_smul_left,htan,mul_zero,sub_zero]
  rw [← hq] at hΦ
  have hExp : HasDerivAt z (-b*z t) t := by
    simpa only [z,id_eq,mul_one,mul_comm] using ((hasDerivAt_id t).const_mul (-b)).exp
  have hc' := hΦ.neg.add ((hExp.pow 2).const_mul M)
  refine ⟨hv.1,hv.2,hc'.congr_deriv (by ring),?_⟩
  have hh : ‖removeRadial (unit (u t)) (‖u t‖⁻¹ • e t)‖ ≤ (2*K)*z t := by
    simpa only [z,mul_assoc] using
      (relative_to_tangent_and_radial (A (face t)) (hnz t hT.le) (hdert hT).2).1
  exact corrected_derivative_control (tangentVelocity_split (A (face t)) (u t) (e t)) hh hM

#print axioms ae_tail_halfRay_chain
#print axioms ae_corrected_energy_of_relative_linear
end
end MAIS.O5ExponentialAngular
