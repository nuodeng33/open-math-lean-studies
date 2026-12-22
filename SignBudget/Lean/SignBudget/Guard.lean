module

public import SignBudget.EndpointLaw
public import SignBudget.PositiveRatio

@[expose] public section

/-!
# A finite test covering a whole terminal interval

Write h=x^v and test against (b x^w)^(2p). The specialized polynomial
equation excludes equality on (0,z] by a reciprocal Cauchy bound.
A single Sturm comparison at z then gives the comparison at every x.
-/

set_option autoImplicit false
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Certificate
open Pencil Pencil.Family

variable {m p v w : ℕ} {x z r b : ℝ}

def check (m p v w : ℕ) (b x : ℝ) : Bool :=
  let F := MvPolynomial.map (Center.atGap (1-x^v)) (rationalScore m p)
  accept (pencil F) (startVec F) ((b*x^w)^(2*p))

theorem check_iff (m p v w : ℕ) (b x : ℝ) :
    check m p v w b x = true ↔ best m p (x^v) < (b*x^w)^(2*p) := by
  unfold check
  rw [rationalScore_eq]
  exact test_iff (by unfold width; positivity) (score_nonneg _ _ _) _

def line (m p v w : ℕ) (b : ℝ) : Poly :=
  let F := momentFamily m p
  ∑ j ∈ Finset.range (Family.length F+1),
    (coeffs F j).comp (X^v) * ((C b*X^w)^(2*p))^j

theorem line_eval (m p v w : ℕ) (b x : ℝ) :
    (line m p v w b).eval x =
      ∑ j ∈ Finset.range (Family.length (momentFamily m p)+1),
        (coeffs (momentFamily m p) j).eval (x^v) * ((b*x^w)^(2*p))^j := by
  simp only [line,eval_finsetSum,eval_mul,eval_comp,eval_pow,eval_X,eval_C]

def safe (f : Poly) (z : ℝ) : Prop :=
  f ≠ 0 ∧ z*(1+(f.reverse.cauchyBound:ℝ)) ≤ 1

theorem safe.ne {f : Poly} (h : safe f z) (hx : 0 < x) (h₁ : x ≤ z) :
    f.eval x ≠ 0 := by
  intro he
  let := invertibleOfNonzero hx.ne'
  have hv := (eval₂_reverse_eq_zero_iff (RingHom.id ℝ) x f).mpr
    (show eval₂ (RingHom.id ℝ) x f = 0 by rwa [eval₂_id])
  rw [eval₂_id, invOf_eq_inv] at hv
  have hb := NNReal.coe_lt_coe.mpr
    (Polynomial.IsRoot.norm_lt_cauchyBound (mt reverse_eq_zero.mp h.1) (a := x⁻¹) hv)
  rw [coe_nnNorm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx)] at hb
  have hh := (mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ 1+(f.reverse.cauchyBound:ℝ))).trans h.2
  have hg := mul_lt_mul_of_pos_left hb hx
  rw [mul_inv_cancel₀ hx.ne'] at hg
  linarith

theorem safe_small {f : Poly} (hf : f ≠ 0) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, safe f x := by
  have hp : 0 < 1+(f.reverse.cauchyBound:ℝ) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hp)] with x hx
  exact ⟨hf,(le_div_iff₀ hp).mp hx.2.le⟩

theorem guard (hp : 0 < p) (h : safe (line m p v w b) z) (hx : 0 < x) (h₁ : x ≤ z) :
    check m p v w b x = check m p v w b z := by
  let g := fun t : ℝ => best m p (t^v) - (b*t^w)^(2*p)
  have hc : ContinuousOn g (Icc x z) := by
    intro t ht
    have ht' : 0 < t := hx.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    exact ((best_continuousAt m p hp (pow_pos ht' v)).comp
      (f := fun t => t^v) (by fun_prop)).sub (by fun_prop)
  have hn : (0:ℝ) ∉ g '' Icc x z := by
    rintro ⟨t,ht,he⟩
    apply h.ne (hx.trans_le ht.1) ht.2
    rw [line_eval,←sub_eq_zero.mp he]
    exact score_equation _ _ _
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,check_iff]
  suffices g x < 0 ↔ g z < 0 by simpa only [g,sub_neg] using this
  constructor
  · intro hl
    by_contra! hu
    exact hn (intermediate_value_Icc h₁ hc ⟨hl.le,hu⟩)
  · intro hl
    by_contra! hu
    exact hn (isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr h₁)
      (left_mem_Icc.mpr h₁) hc ⟨hl.le,hu⟩)

def atNode (m p v w : ℕ) (r b x : ℝ) : Prop :=
  0 < b ∧ check m p v w b x = true ∧ check m p v w (b/r) x = false

def lastNode (m p v w : ℕ) (r b z : ℝ) : Prop :=
  atNode m p v w r b z ∧ safe (line m p v w b) z ∧ safe (line m p v w (b/r)) z

theorem lastNode.all (hp : 0 < p) (hl : lastNode m p v w r b z)
    (hx : 0 < x) (h₁ : x ≤ z) : atNode m p v w r b x :=
  ⟨hl.1.1,(guard hp hl.2.1 hx h₁).trans hl.1.2.1,(guard hp hl.2.2 hx h₁).trans hl.1.2.2⟩


def mass (m p : ℕ) : ℝ := count (2^m) p * (2:ℝ)

theorem mass_pos (m p : ℕ) : 0 < mass m p := by unfold mass count; positivity

theorem best_low (m : ℕ) (hp : 0 < p) (hx : 0 < x) (hx' : x ≤ 1) :
    E m (1-x)^(2*p) ≤ best m p x := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  obtain ⟨P,hP,h⟩ := score_sound m p (1-x) z
  obtain ⟨ε,he,hl⟩ := fits_of_moment (2^m) p (by linarith : 1-x < 1) hp hP.bound
  dsimp only
  rw [h]
  exact (pow_le_pow_left₀ (Bell.error_pos m hx hx').le (E_le hP he) _).trans hl

theorem best_high (m : ℕ) (hp : 0 < p) (hx : 0 < x) :
    best m p x ≤ mass m p * E m (1-x) ^ (2*p) := by
  have hc := mass_pos m p
  have hl : 0 ≤ best m p x := infVal_nonneg (score_nonneg _ _ _)
  let R := (↑(2*p : ℕ) : ℝ)⁻¹
  have ht : (best m p x / mass m p) ^ R ≤ E m (1-x) := by
    apply le_E
    intro P hP ε he
    obtain ⟨z,hz⟩ := score_complete p (1-x) hP
    have h := infVal_le_eval (score_nonneg m p (1-x)) z
    rw [hz] at h
    have h' : best m p x / mass m p ≤ ε ^ (2*p) := by
      rw [div_le_iff₀ hc,mul_comm]
      exact h.trans (moment_le _ _ (by linarith) he)
    have hg := Real.rpow_le_rpow (div_nonneg hl hc.le) h'
      (show (0:ℝ) ≤ (↑(2*p:ℕ):ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast he.1 (by positivity)] at hg
  have hv := pow_le_pow_left₀ (Real.rpow_nonneg (div_nonneg hl hc.le) _) ht (2*p)
  rw [mul_comm,← div_le_iff₀ hc]
  unfold R at hv
  rwa [Real.rpow_inv_natCast_pow (div_nonneg hl hc.le) (by positivity)] at hv

def exponent (v w : ℕ) : ℝ := w / (v:ℝ)

theorem node_ratio (hp : 0 < p) (hv : 0 < v) (hr : 1 < r)
    (hM : mass m p ≤ r^(2*p)) (hx : 0 < x) (hx' : x ≤ 1)
    (h : atNode m p v w r b x) :
    b*(x^v)^exponent v w / E m (1-x^v) ∈ Icc (r^2)⁻¹ (r^2) := by
  have hb := h.1
  have hr' : 0 < r := zero_lt_one.trans hr
  have hxv := pow_pos hx v
  have hxv' := pow_le_one₀ hx.le hx' (n := v)
  have he := Bell.error_pos m hxv hxv'
  have hpow : (x^v)^exponent v w = x^w := by
    rw [exponent,← Real.rpow_natCast_mul hx.le, mul_div_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  rw [hpow]
  have hl := (check_iff _ _ _ _ _ _).mp h.2.1
  have hu : (b/r*x^w)^(2*p) ≤ best m p (x^v) := by
    by_contra! hn
    have ht := (check_iff _ _ _ _ _ _).mpr hn
    simp [h.2.2] at ht
  have hz : E m (1-x^v) < b*x^w :=
    lt_of_pow_lt_pow_left₀ _ (by positivity) ((best_low m hp hxv hxv').trans_lt hl)
  have ht : b/r*x^w ≤ r*E m (1-x^v) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by positivity : 2*p ≠ 0)).mp
    rw [mul_pow r]
    exact hu.trans ((best_high m hp hxv).trans
      (mul_le_mul_of_nonneg_right hM (by positivity)))
  refine ⟨(inv_le_one_of_one_le₀ (one_le_pow₀ hr.le)).trans
    ((one_le_div he).mpr hz.le),(div_le_iff₀ he).mpr ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hr'] at ht
  linarith

end SignBudget.Certificate
