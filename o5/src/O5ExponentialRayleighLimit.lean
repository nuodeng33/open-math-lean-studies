module

public import O5ExponentialRayleighChain
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-! Corrected energy has a limit for the actual finite-operator residual
equation. This uses boundedness of all finite face Rayleigh forms, not
boundedness of the radial error or a postulated limiting eigenvalue. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]

def rayEnergy (energy : ℝ → ℝ) (b M : ℝ) (t : ℝ) : ℝ :=
  -energy t + M*(Real.exp (-b*t))^2

theorem antitone_tail_limit (f : ℝ → ℝ) (T : ℝ)
    (hm : AntitoneOn f (Ici T)) (hb : ∃ B, ∀ t ≥ T, B ≤ f t) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  let g (t : ℝ) := f (max t T)
  have hg : Antitone g := fun a b hab => hm (le_max_right a T) (le_max_right b T) (max_le_max_right _ hab)
  obtain ⟨B,hB⟩ := hb
  have hbelow : BddBelow (range g) := ⟨B, fun z ⟨x,hx⟩ => hx ▸ hB _ (le_max_right _ _)⟩
  refine ⟨⨅ t : ℝ, g t,(tendsto_atTop_ciInf hg hbelow).congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  simp [g,max_eq_left ht]

private theorem bounded_halfRay (A : F → E →L[ℝ] E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, ‖x‖ = 1 → |ray (A i) x/2| ≤ K := by
  classical
  let K := ∑ i : F, ‖A i‖
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨K,hK,fun i x hx => ?_⟩
  have hi : ‖A i‖ ≤ K := Finset.single_le_sum (f := fun i => ‖A i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hp : |ray (A i) x| ≤ K := by
    have h := abs_real_inner_le_norm (A i x) x
    rw [hx,mul_one] at h
    exact h.trans (((A i).le_opNorm x).trans (by rw [hx,mul_one]; exact hi))
  change |ray (A i) x / 2| ≤ K
  rw [abs_div,abs_of_pos (zero_lt_two : (0:ℝ)<2)]
  linarith only [hp,hK]

/-- Under the actual perturbed face equation, the Rayleigh value converges.
Its identification with an eigenvalue is not needed to use the uniform
local square-root slope. -/
theorem ray_limit_of_relative_linear (A : F → E →L[ℝ] E)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric)
    (face : ℝ → F) (u e : ℝ → E) (energy : ℝ → ℝ) (T b M K : ℝ)
    (hb : 0 < b) (hM0 : 0 ≤ M)
    (hnz : ∀ t ≥ T, u t ≠ 0)
    (hE : ContinuousOn energy (Ici T))
    (hL : LocallyLipschitzOn (Ici T) (rayEnergy energy b M))
    (hsel : ∀ t ≥ T, energy t = ray (A (face t)) (unit (u t))/2)
    (hM : 1 ≤ 2*M*b-(2*K)^2/2)
    (hder : ∀ᵐ t : ℝ, T < t →
        HasDerivAt u (A (face t) (u t)+e t) t ∧ ‖e t‖ ≤ K*Real.exp (-b*t)*‖u t‖) :
    ∃ dStar : ℝ, Tendsto (fun t => ray (A (face t)) (unit (u t))) atTop (𝓝 dStar) ∧
      (∀ t ≥ T, 0 ≤ rayEnergy energy b M t+dStar/2) := by
  let v := fun t => tangentVelocity (A (face t)) (u t) (e t)
  let q := fun t => A (face t) (unit (u t)) - ray (A (face t)) (unit (u t)) • unit (u t)
  let z := fun t => Real.exp (-b*t)
  have hc := ae_corrected_energy_of_relative_linear A hA face u e energy T b M K hnz hE hsel hM hder
  have hmono : AntitoneOn (rayEnergy energy b M) (Ici T) := by
    apply MAIS.SelectionExponentialEnvelope.antitoneOn_of_ae_hasDerivAt_nonpos hL
    filter_upwards [hc] with t ht htT
    obtain ⟨_,_,hd,hs⟩ := ht htT
    exact ⟨hd, by nlinarith only [hs, sq_nonneg ‖v t‖, sq_nonneg (z t)]⟩
  obtain ⟨L,hL0,hBL⟩ := bounded_halfRay A
  obtain ⟨ℓ,hℓ⟩ := antitone_tail_limit (rayEnergy energy b M) T hmono ⟨-L, fun t ht => by
    have h := (abs_le.mp (hBL (face t) (unit (u t)) (norm_unit (hnz t ht)))).2
    rw [← hsel t ht] at h
    unfold rayEnergy
    linarith only [h,mul_nonneg hM0 (sq_nonneg (z t))]⟩
  have hzt : Tendsto z atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  have hMs : Tendsto (fun t => -M*(z t)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using (hzt.pow 2).const_mul (-M)
  have hE' : Tendsto energy atTop (𝓝 (-ℓ)) := by
    have ht : Tendsto (fun t => -(rayEnergy energy b M t + -M * z t ^ 2)) atTop (𝓝 (-ℓ)) := by
      simpa only [add_zero] using (hℓ.add hMs).neg
    apply ht.congr'
    exact .of_forall (fun t => by simp only [rayEnergy,z]; ring)
  refine ⟨-2*ℓ, ?_, ?_⟩
  · have h : Tendsto (fun t => 2*energy t) atTop (𝓝 (-2*ℓ)) := by
      simpa only [mul_neg,neg_mul] using (hE'.const_mul (2 : ℝ))
    apply h.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [hsel t ht]
    ring
  · intro t ht
    have hh : ℓ ≤ rayEnergy energy b M t := le_of_tendsto hℓ
      ((eventually_ge_atTop t).mono (fun s hs => hmono ht (ht.trans hs) hs))
    linarith only [hh]

#print axioms ray_limit_of_relative_linear
end
end MAIS.O5ExponentialAngular
