module

public import SignBudget.FourLower

@[expose] public section

/-!
# Endpoint limits at the seventh-order scale

Rescale the residuals on each moving interval. Interpolation gives a
common convergent subsequence for both polynomials in the rescaled
variable, without bounding any of the original program weights.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four
open Jets

def remainder7 (b c : ℝ) : Poly :=
  C (-(1/429)) * hermite + (X^2-1)^7 * (C b*X + C c)

theorem remainder7_deg (b c : ℝ) : (remainder7 b c).natDegree ≤ 15 := by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_C_mul_le _ _).trans hermite_deg) ?_
  compute_degree!

def direction7 (w : Bool) (h : ℝ) := -(point w)*h

def profile7 (P : Poly) (w : Bool) (h : ℝ) : Poly :=
  let t := direction7 w h
  C ((t^7)⁻¹) * (taylor (point w) (P - C (point w))).comp (C t*X)

theorem direction7_abs (w : Bool) {h : ℝ} (hh : 0 < h) : |direction7 w h| = h := by
  cases w <;> simp [direction7,point,abs_of_pos hh]

theorem direction7_ne (w : Bool) {h : ℝ} (hh : 0 < h) : direction7 w h ≠ 0 :=
  abs_pos.mp ((direction7_abs w hh).symm ▸ hh)

theorem direction7_zero (w : Bool) {h : ℕ → ℝ} (hz : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => direction7 w (h n)) atTop (𝓝 0) := by
  simpa only [direction7,mul_zero] using hz.const_mul (-(point w))

theorem profile7_deg {P : Poly} (hp : Feasible 4 P) (w : Bool) (h : ℝ) :
    (profile7 P w h).natDegree ≤ 16 := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [natDegree_taylor]
  have hd : (P-C (point w)).natDegree ≤ 16 :=
    (natDegree_sub_le _ _).trans (max_le hp.bound (by simp))
  exact (Nat.mul_le_mul hd ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans (by simp)

theorem profile7_bound {P : Poly} {h ε : ℝ} (hh : 0 < h)
    (he : Fits P (1-h) ε) (w : Bool) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |(profile7 P w h).eval x| ≤ ε/h^7 := by
  have hz : 1-h*x ∈ Icc (1-h) 1 := by
    obtain ⟨hl,hu⟩ := hx
    constructor <;> nlinarith
  obtain ⟨hu,hl⟩ := he.2 _ hz
  simp only [profile7,eval_mul,eval_comp,eval_C,eval_X,taylor_eval,eval_sub,
    abs_mul,abs_inv,abs_pow,direction7_abs w hh]
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases w
  · rw [show direction7 false h*x+point false = -(1-h*x) by simp [direction7,point];ring]
    simpa [point] using hl
  · rw [show direction7 true h*x+point true = 1-h*x by simp [direction7,point];ring]
    simpa [point] using hu

theorem profile7_coeff_low (P : Poly) (w : Bool) {h : ℝ} (hh : 0 < h)
    (j : ℕ) (hj : j ≤ 7) :
    (taylor (point w) (P-C (point w))).coeff j =
      (profile7 P w h).coeff j * direction7 w h ^ (7-j) := by
  simp only [profile7,coeff_C_mul,comp_C_mul_X_coeff]
  rw [mul_assoc,mul_assoc,←pow_add,Nat.add_sub_of_le hj]
  field_simp [direction7_ne w hh]

theorem profile7_coeff_high (P : Poly) (w : Bool) {h : ℝ} (hh : 0 < h)
    (j : ℕ) (hj : 7 ≤ j) :
    (profile7 P w h).coeff j =
      (taylor (point w) (P-C (point w))).coeff j * direction7 w h ^ (j-7) := by
  simp only [profile7,coeff_C_mul,comp_C_mul_X_coeff]
  rw [show direction7 w h ^ j = direction7 w h ^ (j-7) * direction7 w h ^ 7 by
    rw [←pow_add,Nat.sub_add_cancel hj]]
  field_simp [direction7_ne w hh]

/-- Compactness in bounded degree from finitely many sample values.
Both endpoints are extracted along the same subsequence. -/
private theorem extract7 (p : Bool → ℕ → Poly) (a : ℕ → ℝ) (A : ℝ)
    (dp : ∀ w n, (p w n).natDegree ≤ 16)
    (bd : ∀ w n, ∀ x ∈ Icc (0:ℝ) 1, |(p w n).eval x| ≤ a n)
    (ha : Tendsto a atTop (𝓝 A)) :
    ∃ (φ : ℕ → ℕ) (Q : Bool → Poly), StrictMono φ ∧
      (∀ w j, Tendsto (fun n => (p w (φ n)).coeff j) atTop (𝓝 ((Q w).coeff j))) ∧
      ∀ w, ∀ x ∈ Icc (0:ℝ) 1, |(Q w).eval x| ≤ A := by
  let S := degreeLE ℝ (16 : WithBot ℕ)
  let v (i : Fin 17) := (i.val : ℝ)/17
  have hv : Function.Injective v := by
    intro i j he
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ (by norm_num : (17:ℝ) ≠ 0)).mp he)
  have hv' (i : Fin 17) : v i ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold v; positivity,(div_le_one (by norm_num : (0:ℝ) < 17)).mpr ?_⟩
    exact_mod_cast i.isLt.le
  let M : S →ₗ[ℝ] (Fin 17 → ℝ) :=
    LinearMap.pi fun i => (leval (v i)).comp S.subtype
  have hinj : M.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    have hdeg : (f:Poly).natDegree ≤ 16 :=
      natDegree_le_of_degree_le (mem_degreeLE.mp f.2)
    exact (f:Poly).eq_zero_of_natDegree_lt_card_of_eval_eq_zero hv
      (fun i => congrFun hf i) (by simp; omega)
  obtain ⟨B,hB⟩ := M.exists_leftInverse_of_injective hinj
  let s (w : Bool) (n : ℕ) : S := ⟨p w n,mem_degreeLE.mpr (degree_le_of_natDegree_le (dp w n))⟩
  let t (n : ℕ) (w : Bool) := M (s w n)
  obtain ⟨K,hK⟩ := ha.bddAbove_range
  let b : Bool → Fin 17 → ℝ := fun _ _ => K
  have hb (n : ℕ) : t n ∈ Icc (-b) b := by
    have h (w : Bool) (i : Fin 17) := abs_le.mp
      ((bd w n (v i) (hv' i)).trans (hK (mem_range_self n)))
    exact ⟨fun w i => (h w i).1,fun w i => (h w i).2⟩
  obtain ⟨y,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hb
  refine ⟨φ,fun w => B (y w), hφ,?_,?_⟩
  · intro w j
    let D := ((lcoeff ℝ j).comp S.subtype).comp B
    have hc : Continuous D := D.continuous_of_finiteDimensional
    have hl := (hc.tendsto _).comp ((continuous_apply w).tendsto _ |>.comp ht)
    have key (n : ℕ) : D (t n w) = (p w n).coeff j := by
      change (lcoeff ℝ j) (S.subtype ((B.comp M) (s w n))) = _
      rw [hB]
      rfl
    exact hl.congr (fun n => key (φ n))
  · intro w x hx
    let D := ((leval x).comp S.subtype).comp B
    have hc : Continuous D := D.continuous_of_finiteDimensional
    have hl := (hc.tendsto _).comp ((continuous_apply w).tendsto _ |>.comp ht)
    have key (n : ℕ) : D (t n w) = (p w n).eval x := by
      change leval x (S.subtype ((B.comp M) (s w n))) = _
      rw [hB]
      rfl
    apply le_of_tendsto_of_tendsto hl.abs (ha.comp hφ.tendsto_atTop)
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply,key]
      exact bd w (φ n) x hx

theorem profile7_limits (h ε : ℕ → ℝ) (P : ℕ → Poly) (C₀ : ℝ)
    (hh : ∀ n, 0 < h n) (hp : ∀ n, Feasible 4 (P n))
    (he : ∀ n, Fits (P n) (1-h n) (ε n))
    (hl : Tendsto (fun n => ε n / (h n)^7) atTop (𝓝 C₀)) :
    ∃ (φ : ℕ → ℕ) (Q : Bool → Poly), StrictMono φ ∧
      (∀ w j, Tendsto (fun n => (profile7 (P (φ n)) w (h (φ n))).coeff j)
        atTop (𝓝 ((Q w).coeff j))) ∧
      ∀ w, ∀ x ∈ Icc (0:ℝ) 1, |(Q w).eval x| ≤ C₀ :=
  extract7 (fun w n => profile7 (P n) w (h n)) _ _
    (fun w n => profile7_deg (hp n) w _) (fun w n _ hx => profile7_bound (hh n) (he n) w hx) hl

end SignBudget.Four
