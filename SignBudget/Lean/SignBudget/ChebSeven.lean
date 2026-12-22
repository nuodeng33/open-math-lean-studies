module

public import SignBudget.ProfileSeven
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

@[expose] public section

/-!
# A sharp two-endpoint inequality for the fourth budget

The two limiting polynomials on [0,1] have degree at most seven when
the last coefficient of the original outputs stays bounded. An affine
change of interval and the Chebyshev leading-coefficient extremum give
the factor 8192 at each endpoint.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four

private theorem top7 {Q : Poly} (hQ : Q.natDegree ≤ 7) :
    (taylor (1/2) Q).coeff 7 = Q.coeff 7 := by
  rcases hQ.eq_or_lt with he|he
  · rw [←he,coeff_taylor_natDegree,coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt he,coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_taylor]
      exact he)]

theorem sharp7 {Q : Poly} {C₀ : ℝ} (hQ : Q.natDegree ≤ 7)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |Q.eval x| ≤ C₀) :
    |Q.coeff 7| ≤ 8192*C₀ := by
  have hc : 0 ≤ C₀ := (abs_nonneg _).trans (hb 0 ⟨le_rfl,zero_le_one⟩)
  apply le_of_forall_gt_imp_ge_of_dense
  intro e he
  let A := e/8192
  have ha : C₀ < A := by unfold A; linarith
  have hp := hc.trans_lt ha
  let V := C A⁻¹ * (taylor (1/2) Q).comp (C (1/2)*X)
  have hd : V.natDegree ≤ 7 := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [natDegree_taylor]
    exact (Nat.mul_le_mul hQ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans (by simp)
  have hv (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : |V.eval x| ≤ 1 := by
    simp only [V,eval_mul,eval_C,eval_comp,eval_X,taylor_eval,abs_mul,abs_inv,abs_of_pos hp]
    rw [inv_mul_le_iff₀ hp,mul_one]
    exact (hb _ (by obtain ⟨l,r⟩ := hx; constructor <;> linarith)).trans ha.le
  have hu := Chebyshev.coeff_le_of_forall_abs_le_one (degree_le_of_natDegree_le hd) hv
  have hn := Chebyshev.coeff_le_of_forall_abs_le_one
    (n := 7) (P := -V) (by rw [degree_neg]; exact degree_le_of_natDegree_le hd)
    (by intro x hx; simpa only [eval_neg,abs_neg] using hv x hx)
  rw [coeff_neg] at hn
  have hc' : V.coeff 7 = A⁻¹ * (Q.coeff 7 * (1/2)^7) := by
    unfold V
    rw [coeff_C_mul,comp_C_mul_X_coeff,top7 hQ]
  rw [hc'] at hu hn
  norm_num at hu hn
  field_simp at hu hn
  rw [abs_le]
  unfold A at *
  constructor <;> linarith

theorem slope7_bound (Q : Bool → Poly) {C₀ : ℝ}
    (hQ : ∀ w, (Q w).natDegree ≤ 7)
    (hb : ∀ w, ∀ x ∈ Icc (0:ℝ) 1, |(Q w).eval x| ≤ C₀) :
    |slope7 Q| + |intercept7 Q| ≤ 131072*C₀/429 := by
  have h₁ := abs_le.mp (sharp7 (hQ true) (hb true))
  have h₂ := abs_le.mp (sharp7 (hQ false) (hb false))
  unfold slope7 intercept7
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [add_max,max_add,max_le_iff]
  constructor <;> constructor <;> linarith

/-- Subsequential limit of the two jets modulo (X²-1)^8, with the
sharp constraint on the last two coefficients when the top coefficient
of the original outputs is bounded along the extracted subsequence. -/
theorem seven_limit (h ε : ℕ → ℝ) (P : ℕ → Poly) (C₀ : ℝ)
    (hh : ∀ n, 0 < h n) (_h1 : ∀ n, h n < 1)
    (hz : Tendsto h atTop (𝓝 0)) (hp : ∀ n, Feasible 4 (P n))
    (he : ∀ n, Fits (P n) (1-h n) (ε n))
    (hl : Tendsto (fun n => ε n / (h n)^7) atTop (𝓝 C₀)) :
    ∃ (b c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n j => (cut (C (2048/429)*P (φ n))).coeff j)
        atTop (𝓝 (remainder7 b c).coeff) ∧
      ((∃ K : ℝ, ∀ n, |(C (2048/429)*P (φ n)).coeff 16| ≤ K) →
        |b|+|c| ≤ 131072*C₀/429) := by
  obtain ⟨φ,Q,hφ,hQ,hb⟩ := profile7_limits h ε P C₀ hh hp he hl
  refine ⟨slope7 Q,intercept7 Q,φ,hφ,?_,?_⟩
  · exact rem7_limit (h ∘ φ) (P ∘ φ) Q (fun n => hh _) (hz.comp hφ.tendsto_atTop)
      (fun n => hp _) hQ
  · intro hk
    exact slope7_bound Q
      (profile7_degree_drop (h ∘ φ) (P ∘ φ) Q (fun n => hh _) (hz.comp hφ.tendsto_atTop)
        (fun n => hp _) hQ hk) hb

end SignBudget.Four
