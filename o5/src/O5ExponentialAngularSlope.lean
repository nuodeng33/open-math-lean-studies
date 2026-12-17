module

public import MAISSelectionFaceRayleigh
public import MAISSelectionExponentialEnvelope

@[expose] public section

/-! The exponential angular rate uses a quadratic spectral gap, not a
general analytic gradient inequality. This only discharges the pointwise
dissipation/slope step; it does not presume the normalized flow exists. -/
open InnerProductSpace
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem corrected_derivative_control {q v e : E} (hv : v = q + e)
    {z K b C : ℝ} (he : ‖e‖ ≤ K*z)
    (hC : 1 ≤ 2*C*b-K^2/2) :
    ‖v‖^2/2 + z^2 ≤ inner ℝ q v + 2*C*b*z^2 := by
  have hq : q = v-e := by rw [hv]; abel
  have hinner : inner ℝ e v ≤ ‖e‖ * ‖v‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hmul := mul_le_mul_of_nonneg_right he (norm_nonneg v)
  have hyoung : inner ℝ e v ≤ (‖v‖^2 + K^2*z^2)/2 := by
    nlinarith only [hinner,hmul,sq_nonneg (‖v‖-K*z)]
  have hb := mul_le_mul_of_nonneg_right hC (sq_nonneg z)
  rw [hq, inner_sub_left, real_inner_self_eq_norm_sq]
  nlinarith only [hyoung,hb]

omit [InnerProductSpace ℝ E] in
theorem corrected_slope_control {q v e : E} (hv : v = q + e)
    {z K C d dStar gap : ℝ} (hz : 0 ≤ z) (hK : 0 ≤ K) (he : ‖e‖ ≤ K*z)
    (hC : 0 ≤ C) (hgap : |d-dStar| ≤ C*‖q‖^2)
    {M : ℝ} (hM : 0 ≤ M) (ha : gap = (dStar-d)/2 + M*z^2) :
    Real.sqrt gap ≤ (Real.sqrt C*(K+1)+Real.sqrt M)*(‖v‖+z) := by
  have hq : ‖q‖ ≤ ‖v‖ + ‖e‖ := by
    rw [show q = v + (-e) by rw [hv]; abel]
    simpa only [norm_neg] using norm_add_le v (-e)
  have hq' : ‖q‖ ≤ (K+1)*(‖v‖+z) := by
    calc
      _ ≤ ‖v‖+‖e‖ := hq
      _ ≤ ‖v‖+K*z := add_le_add_right he _
      _ ≤ _ := by nlinarith only [hz,mul_nonneg hK (norm_nonneg v)]
  have hUg : gap ≤ C * ‖q‖^2 + M*z^2 := by
    have hh : dStar-d ≤ |d-dStar| := by simpa only [neg_sub] using neg_le_abs (d-dStar)
    nlinarith only [ha,hh,hgap, mul_nonneg hC (sq_nonneg ‖q‖)]
  have hR : 0 ≤ Real.sqrt C * ‖q‖ + Real.sqrt M * z := by positivity
  have hs : Real.sqrt gap ≤ Real.sqrt C * ‖q‖ + Real.sqrt M * z := by
    apply (Real.sqrt_le_left hR).2
    calc
      _ ≤ _ := hUg
      _ = (Real.sqrt C * ‖q‖)^2 + (Real.sqrt M * z)^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hM]
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg q))
          (mul_nonneg (Real.sqrt_nonneg M) hz)]
  refine hs.trans ?_
  calc
    _ ≤ Real.sqrt C * ((K+1)*(‖v‖+z)) + Real.sqrt M * (‖v‖+z) :=
      add_le_add (mul_le_mul_of_nonneg_left hq' (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg v)) (Real.sqrt_nonneg _))
    _ = _ := by ring


open MeasureTheory Set
/-- For the corrected Rayleigh energy, a square-root slope bound and
dissipation imply strict exponential contraction of the scalar gap.
The input curve uses the same almost-everywhere derivative convention
as the original ReLU integral flow. -/
theorem corrected_gap_exponential_envelope {T a b L : ℝ}
    {s s' D z : ℝ → ℝ} (ha : T ≤ a) (hab : a ≤ b) (hL : 0 < L)
    (hs : LocallyLipschitzOn (Ici T) s)
    (h : ∀ᵐ t : ℝ, T < t → HasDerivAt s (s' t) t ∧
      0 ≤ s t ∧ 0 ≤ D t ∧ 0 ≤ z t ∧
      ((D t)^2+(z t)^2)/2 ≤ -s' t ∧ Real.sqrt (s t) ≤ L*(D t+z t)) :
    s b ≤ s a * Real.exp (-(1/(4*L^2))*(b-a)) := by
  apply MAIS.SelectionExponentialEnvelope.exponential_envelope ha hab hs
  filter_upwards [h] with t ht hT
  rcases ht hT with ⟨hder, hst, hD, hz, hdis, hgrad⟩
  refine ⟨hder,?_⟩
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 hgrad
  rw [Real.sq_sqrt hst, mul_pow] at hsq
  have hsum : (D t+z t)^2 ≤ 2*((D t)^2+(z t)^2) := by
    nlinarith only [sq_nonneg (D t-z t)]
  have hb := mul_le_mul_of_nonneg_left hsum (sq_nonneg L)
  have hd := mul_le_mul_of_nonneg_left hdis (by positivity : 0 ≤ 4*L^2)
  have hfinal : s t ≤ (-s' t)*(4*L^2) := by nlinarith only [hsq,hb,hd]
  have H := (div_le_iff₀ (by positivity : 0 < 4*L^2)).2 hfinal
  rw [show -(1 / (4*L^2)) * s t = -(s t / (4*L^2)) by ring]
  linarith only [H]

section Family
open MAIS.SelectionFaceRayleigh
variable {F : Type*} [Fintype F] {H : F → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, FiniteDimensional ℝ (H i)]

/-- Common pointwise slope bound on the whole finite fan (including faces
without the reference eigenvalue). -/
theorem exists_square_root_slope (A : ∀ i, H i →ₗ[ℝ] H i)
    (hA : ∀ i, (A i).IsSymmetric) (dStar K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ i x (v e : H i) z,
      ‖x‖ = 1 → |rayleigh (A i) x-dStar| ≤ δ → 0 ≤ z →
      v = residual (A i) x + e → ‖e‖ ≤ K*z →
      Real.sqrt ((dStar-rayleigh (A i) x)/2 + M*z^2) ≤ L*(‖v‖+z) := by
  obtain ⟨δ,hδ,hgap⟩ := exists_uniform_rayleigh_gap A hA dStar
  refine ⟨δ,Real.sqrt (1/δ)*(K+1)+Real.sqrt M,hδ,by positivity,?_⟩
  intro i x v e z hx hnear hz hv he
  exact corrected_slope_control hv hz hK he (by positivity) (hgap i x hx hnear).1 hM rfl
end Family

#print axioms corrected_derivative_control
#print axioms corrected_gap_exponential_envelope
#print axioms exists_square_root_slope
end
end MAIS.O5ExponentialAngular
