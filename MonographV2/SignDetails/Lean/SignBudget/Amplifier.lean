module

public import SignBudget.Model

@[expose] public section

/-!
# A dyadic Chebyshev amplifier

A shifted Chebyshev polynomial localizes a nonnegative gain near zero.
The fresh input square and the same Chebyshev chain suffice for both signs.
-/

set_option autoImplicit false

open Set Polynomial
noncomputable section
namespace SignBudget

namespace Amplifier

/-- The degree `2^k` Chebyshev polynomial applied to a real argument. -/
def wave : ℕ → ℝ → ℝ
  | 0, z => z
  | k+1, z => 2 * (wave k z * wave k z) - 1

/-- Apply the same chain to a computed polynomial. -/
def chain : ℕ → Poly → Poly
  | 0, p => p
  | k+1, p => C 2 * (chain k p * chain k p) - C 1

theorem eval_chain (k : ℕ) (p : Poly) (x : ℝ) :
    (chain k p).eval x = wave k (p.eval x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain, wave, ih]

theorem feasible_chain {m : ℕ} {p : Poly} (hp : Feasible m p) (k : ℕ) :
    Feasible (m+k) (chain k p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    obtain ⟨S, hS, h⟩ := ih
    have h' := hS.gate h h
    exact ⟨_, h', Submodule.sub_mem _ (scale 2 (made S _ _)) (h'.const_mem 1)⟩

theorem wave_unit (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |wave k x| ≤ 1 := by
  induction k with
  | zero => exact abs_le.mpr hx
  | succ k ih =>
    have ⟨h1,h2⟩ := abs_le.mp ih
    rw [wave]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (wave k x)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]⟩

theorem wave_mono (k : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    1 ≤ wave k x ∧ wave k x ≤ wave k y := by
  induction k with
  | zero => exact ⟨hx,hxy⟩
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih
    rw [wave, wave]
    constructor
    · nlinarith
    · nlinarith

def lam (z : ℝ) : ℝ := 1 + z + Real.sqrt (z * (2+z))

theorem lam_one {z : ℝ} (hz : 0 ≤ z) : 1 ≤ lam z := by
  unfold lam
  linarith [Real.sqrt_nonneg (z * (2+z))]

theorem wave_formula (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    wave k (1+z) = (lam z ^ (2^k) + (lam z ^ (2^k))⁻¹) / 2 := by
  have hp : 0 < lam z := by linarith [lam_one hz]
  induction k with
  | zero =>
    have hh : (1+z+Real.sqrt (z * (2+z))) * (1+z-Real.sqrt (z * (2+z))) = 1 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ z * (2+z) by positivity)]
    have hi : (lam z)⁻¹ = 1+z-Real.sqrt (z*(2+z)) := by
      exact inv_eq_of_mul_eq_one_right hh
    rw [wave, pow_zero, pow_one, hi, lam]
    ring
  | succ k ih =>
    rw [wave, ih, pow_succ 2 k, pow_mul]
    have hn : lam z ^ (2^k) ≠ 0 := by positivity
    field_simp
    ring

theorem wave_sandwich (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    lam z ^ (2^k) / 2 ≤ wave k (1+z) ∧ wave k (1+z) ≤ lam z ^ (2^k) := by
  rw [wave_formula k hz]
  have h : 1 ≤ lam z ^ (2^k) := one_le_pow₀ (lam_one hz)
  have ha : 0 < lam z ^ (2^k) := by linarith
  constructor
  · linarith [inv_pos.mpr ha]
  · linarith [inv_le_one_of_one_le₀ h]

theorem lam_start {q : ℝ} (hq : 0 ≤ q) : 1+q ≤ lam (q^2) := by
  have hl : q ≤ Real.sqrt (q^2 * (2+q^2)) :=
    (Real.le_sqrt hq (by positivity)).mpr (by nlinarith [sq_nonneg (q^2)])
  unfold lam
  nlinarith

theorem lam_difference {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hx : 0 ≤ x) (hxq : x ≤ q) :
    x^2 ≤ 2*q*(lam (q^2)-lam (q^2-x^2)) ∧
    q*(lam (q^2)-lam (q^2-x^2)) ≤ 5*x^2 ∧ lam (q^2) ≤ 4 := by
  let z := q^2 - x^2
  have hz : 0 ≤ z := by unfold z; nlinarith
  have hzq : z ≤ q^2 := sub_le_self _ (sq_nonneg x)
  have hzb : z ≤ 1 := by nlinarith
  let a := Real.sqrt (q^2 * (2+q^2))
  let b := Real.sqrt (z * (2+z))
  have ha : a^2 = q^2 * (2+q^2) := Real.sq_sqrt (by positivity)
  have hb : b^2 = z * (2+z) := Real.sq_sqrt (by positivity)
  have hapos : 0 ≤ a := Real.sqrt_nonneg _
  have hbpos : 0 ≤ b := Real.sqrt_nonneg _
  have haq : q ≤ a := by nlinarith [sq_nonneg (q^2)]
  have hsmall : a ≤ 2*q := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 1-q^2 by nlinarith)]
  have hdiff : (a-b)*(a+b) = x^2 * (2+q^2+z) := by
    have heq : q^2-z = x^2 := by unfold z; ring
    linear_combination ha - hb + (2+q^2+z) * heq
  have hba : b ≤ a := by nlinarith [show 0 ≤ x^2 * (2+q^2+z) by positivity]
  have hlin : lam (q^2)-lam (q^2-x^2) = x^2 + (a-b) := by
    unfold lam
    change 1 + q^2 + a - (1 + (q^2 - x^2) + b) = _
    ring
  rw [hlin]
  refine ⟨?_,?_,?_⟩
  · have hl := mul_le_mul_of_nonneg_left (show a+b ≤ 4*q by linarith)
      (sub_nonneg.mpr hba)
    have hr := mul_le_mul_of_nonneg_left (show 2 ≤ 2+q^2+z by nlinarith)
      (sq_nonneg x)
    linarith [show 0 ≤ q*x^2 by positivity]
  · have hl := mul_le_mul_of_nonneg_left (show q ≤ a+b by linarith)
      (sub_nonneg.mpr hba)
    have hr := mul_le_mul_of_nonneg_left (show 2+q^2+z ≤ 4 by nlinarith)
      (sq_nonneg x)
    linarith [mul_le_mul_of_nonneg_right hq' (sq_nonneg x)]
  · change 1 + q^2 + a ≤ 4
    nlinarith

theorem lam_ratio {n : ℕ} {q x w : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hx : 0 ≤ x) (hxq : x ≤ q)
    (hn : (n:ℝ) = q*w^2) :
    let r := lam (q^2-x^2) / lam (q^2)
    0 ≤ r ∧ r ≤ 1 ∧ (w*x)^2 ≤ 8*n*(1-r) ∧ n*(1-r) ≤ 5*(w*x)^2 := by
  dsimp only
  have h1 := lam_one (show 0 ≤ q^2 - x^2 by nlinarith)
  have h2 := lam_one (sq_nonneg q)
  have hpos : 0 < lam (q^2) := by linarith
  obtain ⟨hlo,hhi,h4⟩ := lam_difference hq hq' hx hxq
  have hdiff : 0 ≤ lam (q^2) - lam (q^2-x^2) := by
    exact nonneg_of_mul_nonneg_right ((sq_nonneg x).trans hlo) (by positivity)
  have heq : 1 - lam (q^2-x^2) / lam (q^2) =
      (lam (q^2)-lam (q^2-x^2)) / lam (q^2) := by
    rw [sub_div, div_self hpos.ne']
  refine ⟨div_nonneg (by linarith) hpos.le,
    (div_le_one hpos).mpr (sub_nonneg.mp hdiff),?_,?_⟩
  · rw [heq, hn, ← mul_div_assoc, le_div_iff₀ hpos]
    have h := mul_le_mul_of_nonneg_left h4 (sq_nonneg x)
    have h' := mul_le_mul_of_nonneg_left (show x^2*lam (q^2) ≤
        8*q*(lam (q^2)-lam (q^2-x^2)) by linarith) (sq_nonneg w)
    linarith
  · rw [heq, hn, ← mul_div_assoc, div_le_iff₀ hpos]
    have h := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
    have h' := mul_le_mul_of_nonneg_left (show q*(lam (q^2)-lam (q^2-x^2)) ≤
        5*x^2*lam (q^2) by linarith) (sq_nonneg w)
    linarith

def gain (k : ℕ) (q x : ℝ) : ℝ :=
  wave k (1 + q^2 - x^2) / wave k (1 + q^2)

theorem gain_sandwich (k : ℕ) {q x : ℝ} (hx : 0 ≤ x) (hxq : x ≤ q) :
    let r := lam (q^2-x^2) / lam (q^2)
    0 ≤ gain k q x ∧ gain k q x ≤ 1 ∧
    r^(2^k) / 2 ≤ gain k q x ∧ gain k q x ≤ 2*r^(2^k) := by
  dsimp only
  unfold gain
  rw [add_sub_assoc]
  have hz : 0 ≤ q^2 - x^2 := by nlinarith
  have ⟨hl,hm⟩ := wave_mono k (show 1 ≤ 1 + (q^2-x^2) by linarith)
    (show 1 + (q^2-x^2) ≤ 1 + q^2 by nlinarith)
  have hd : 0 < wave k (1+q^2) := by linarith
  have hpos : 0 < lam (q^2) := by linarith [lam_one (sq_nonneg q)]
  have hn : 0 < lam (q^2)^(2^k) := by positivity
  have H := wave_sandwich k hz
  have D := wave_sandwich k (sq_nonneg q)
  rw [div_pow]
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr hm, ?_, ?_⟩
  · rw [div_right_comm]
    exact div_le_div₀ (by linarith) H.1 hd D.2
  · rw [← mul_div_assoc, mul_comm 2, ← div_div_eq_mul_div]
    exact div_le_div₀ (by linarith [H.2]) H.2 (by positivity) D.1

theorem power_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    1-n*(1-r) ≤ r^n ∧ r^n * (1+n*(1-r)) ≤ 1 := by
  have hl := one_add_mul_le_pow (show -2 ≤ -(1-r) by linarith) n
  rw [show 1 + -(1-r) = r by ring] at hl
  refine ⟨by linarith, ?_⟩
  have hb := one_add_mul_le_pow (show -2 ≤ 1-r by linarith) n
  calc
    _ ≤ r^n * (1+(1-r))^n := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (r*(1+(1-r)))^n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg hr (by linarith)) (by nlinarith [sq_nonneg (r-1)])

theorem gain_inner {k : ℕ} {q w x : ℝ} (hw : 0 < w)
    (hq : 0 < q) (hq' : q ≤ 1) (hx : 0 ≤ x) (hxq : x ≤ q)
    (hn : ((2^k : ℕ):ℝ) = q*w^2) :
    w*x*(gain k q x)^2 ≤ 3 ∧ (w*x ≤ 1/4 → 1/4 ≤ gain k q x) := by
  let r := lam (q^2-x^2) / lam (q^2)
  let n := 2^k
  have ⟨hr,hr',ha,hb⟩ := lam_ratio hq hq' hx hxq hn
  have ⟨hl,hu⟩ := power_bound hr hr' n
  have ⟨hg,hg',hg₁,hg₂⟩ := gain_sandwich k hx hxq
  have h₀ : 0 ≤ w*x := mul_nonneg hw.le hx
  have h₁ : 0 ≤ r^n := pow_nonneg hr _
  have h₂ : r^n * (8+(w*x)^2) ≤ 8 := by
    have h := mul_le_mul_of_nonneg_left ha h₁
    change r^n * (1+n*(1-r)) ≤ 1 at hu
    change r^n * (w*x)^2 ≤ r^n * (8*n*(1-r)) at h
    linarith
  constructor
  · have h₃ := mul_le_mul_of_nonneg_right
      (show 2*(w*x)*8 ≤ 3*(8+(w*x)^2) by nlinarith [sq_nonneg (3*(w*x)-8)])
      h₁
    have h₄ := mul_le_mul_of_nonneg_left
      (show (gain k q x)^2 ≤ 2*r^n by
        have h : gain k q x ≤ 2*r^n := hg₂
        nlinarith) h₀
    linarith
  · intro h
    change 1-n*(1-r) ≤ r^n at hl
    change n*(1-r) ≤ 5*(w*x)^2 at hb
    change r^n/2 ≤ gain k q x at hg₁
    nlinarith

theorem normalizer {k d a : ℕ} (hd : 0 < d)
    (ha : k ≤ a) (he : 2^k = d*a) :
    (2 : ℝ)^k / 2 ≤ wave k (1 + ((d : ℝ)⁻¹)^2) := by
  have hpos : 0 < (d:ℝ) := by exact_mod_cast hd
  have hstart : 2 ≤ lam (((d:ℝ)⁻¹)^2)^d := by
    have hb := one_add_mul_le_pow (show -2 ≤ (d:ℝ)⁻¹ by
      linarith [inv_pos.mpr hpos]) d
    rw [mul_inv_cancel₀ hpos.ne'] at hb
    have hh := lam_start (inv_pos.mpr hpos).le
    exact le_trans (show (2:ℝ) ≤ (1+(d:ℝ)⁻¹)^d by linarith)
      (pow_le_pow_left₀ (by positivity) hh _)
  apply le_trans _ (wave_sandwich k (sq_nonneg ((d:ℝ)⁻¹))).1
  rw [he,pow_mul]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha).trans
      (pow_le_pow_left₀ (by norm_num) hstart _)) (by norm_num)

theorem dyadic_data {t h : ℕ} (hle : h ≤ t)
    (hh : 2*t ≤ 4^h) :
    let q := ((2^(t-h) : ℕ) : ℝ)⁻¹
    let w := (2:ℝ)^t
    let k := t+h
    0 < q ∧ q ≤ 1 ∧ 1 ≤ w*q ∧ ((2^k : ℕ):ℝ) = q*w^2 ∧
    (2:ℝ)^k / 2 ≤ wave k (1+q^2) ∧ w ≤ (2:ℝ)^k := by
  have hNat : (2:ℕ)^(t+h) = 2^(t-h)*4^h := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  dsimp only
  have hrd : 1 ≤ (2:ℝ)^(t-h) := one_le_pow₀ (by norm_num)
  have hdp : 0 < ((2^(t-h) : ℕ):ℝ) := by positivity
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by push_cast; exact hrd), ?_, ?_,
    normalizer (by positivity) (by omega) hNat,
    pow_le_pow_right₀ (by norm_num) (by omega)⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ hdp, one_mul]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · push_cast
    rw [inv_mul_eq_div, eq_div_iff (by positivity : (2:ℝ)^(t-h) ≠ 0),
      ← pow_add, ← pow_mul]
    congr 1
    omega

theorem gain_outer {k : ℕ} {q w x : ℝ} (hw : 0 < w) (hw' : w ≤ (2:ℝ)^k)
    (hq : 0 < q) (hqx : q ≤ x) (hx' : x ≤ 1)
    (hD : (2:ℝ)^k / 2 ≤ wave k (1+q^2)) :
    w*x*(gain k q x)^2 ≤ 3 := by
  have hx : 0 < x := hq.trans_le hqx
  have h : |wave k (1+q^2-x^2)| ≤ 1 :=
    wave_unit k ⟨by nlinarith, by nlinarith⟩
  have hd : 0 < wave k (1+q^2) := by linarith
  have hw1 : 1 ≤ wave k (1+q^2) :=
    (wave_mono k (show 1 ≤ 1+q^2 by nlinarith) le_rfl).1
  have h₁ : |gain k q x| ≤ 1 := by
    unfold gain
    rw [abs_div,abs_of_pos hd,div_le_one hd]
    exact h.trans hw1
  have h₂ : w*x*|gain k q x| ≤ 2 := by
    unfold gain
    rw [abs_div,abs_of_pos hd, ← mul_div_assoc, div_le_iff₀ hd]
    exact le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ w*x))
      (by nlinarith)
  rw [← sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ w*x*|gain k q x|)]

def value (k : ℕ) (q w x : ℝ) : ℝ := x*(1 + w*(gain k q x)^2)/4

theorem scaled_bounds {k : ℕ} {q w x a : ℝ} (hw : 0 < w) (hw' : w ≤ (2:ℝ)^k)
    (hq : 0 < q) (hq' : q ≤ 1) (hwq : 1 ≤ w*q)
    (hn : ((2^k : ℕ):ℝ) = q*w^2)
    (hD : (2:ℝ)^k / 2 ≤ wave k (1+q^2))
    (ha : 0 < a) (ha' : a ≤ 1)
    (hx : a*(w^2)⁻¹ ≤ x) (hx' : x ≤ 1) :
    value k q w x ∈ Icc (a*(w*64)⁻¹) 1 := by
  have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h : w*x*(gain k q x)^2 ≤ 3 ∧ (w*x ≤ 1/4 → 1/4 ≤ gain k q x) := by
    rcases le_total x q with h | h
    · exact gain_inner hw hq hq' hx₀.le h hn
    · exact ⟨gain_outer hw hw' hq h hx' hD, fun e => by nlinarith⟩
  unfold value
  constructor
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rcases le_total (w*x) (1/4) with hsmall | hlarge
    · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hx
      have hb : 1/16 ≤ (gain k q x)^2 := by nlinarith [h.2 hsmall]
      have hc := mul_le_mul hx hb (by norm_num) (by positivity)
      linarith [show 0 ≤ w*x by positivity]
    · linarith [show 0 ≤ x*w^2*(gain k q x)^2 by positivity]
  · linarith [h.1]

def poly (k : ℕ) (q w : ℝ) : Poly :=
  let R := C (wave k (1+q^2))⁻¹ * chain k (C (1+q^2) - X*X)
  C (1/4) * (X * (C 1 + C w * (R * R)))

theorem eval_poly (k : ℕ) (q w x : ℝ) :
    (poly k q w).eval x = value k q w x := by
  simp only [poly, eval_mul, eval_C, eval_X, eval_add, eval_chain, eval_sub,
    value, gain, div_eq_mul_inv, sq]
  ring

theorem value_odd (k : ℕ) (q w x : ℝ) :
    -value k q w (-x) = value k q w x := by
  simp [value,gain]
  ring

theorem poly_feasible (k : ℕ) (q w : ℝ) : Feasible (k+3) (poly k q w) := by
  have hb := Built.start.gate Built.start.x_mem Built.start.x_mem
  have hc : Feasible 1 (C (1+q^2) - X*X) :=
    ⟨_, hb, Submodule.sub_mem _ (hb.const_mem _) (made _ _ _)⟩
  obtain ⟨S,hS,h⟩ := feasible_chain hc k
  have hr := scale (wave k (1+q^2))⁻¹ h
  have hu := hS.gate hr hr
  have hv := Submodule.add_mem _ (hu.const_mem 1) (scale w
    (made S (C (wave k (1+q^2))⁻¹ * chain k (C (1+q^2) - X*X))
      (C (wave k (1+q^2))⁻¹ * chain k (C (1+q^2) - X*X))))
  have hf := hu.gate hu.x_mem hv
  rw [show k+3 = 1+k+1+1 by omega]
  exact ⟨_, hf, scale (1/4) (made _ _ _)⟩

theorem scaled_block (t h : ℕ) (hle : h ≤ t) (hh : 2*t ≤ 4^h)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ p, Feasible (t+h+3) p ∧
      Moves p (a*((2:ℝ)^(2*t))⁻¹) (a*((2:ℝ)^(t+6))⁻¹) := by
  let q := ((2^(t-h) : ℕ) : ℝ)⁻¹
  let w := (2:ℝ)^t
  obtain ⟨hq,hq',hwq,hn,hD,hw'⟩ := dyadic_data hle hh
  refine ⟨poly (t+h) q w, poly_feasible _ _ _, ?_⟩
  intro x hx
  rw [eval_poly, eval_poly, value_odd]
  have hpow : (2:ℝ)^(2*t) = w^2 := by rw [mul_comm, pow_mul]
  have hpow' : (2:ℝ)^(t+6) = w*64 := by rw [pow_add]; norm_num [w]
  rw [hpow] at hx
  rw [hpow']
  have hfit := scaled_bounds (by positivity) hw' hq hq' hwq hn hD ha ha' hx.1 hx.2
  exact ⟨hfit,hfit⟩

end Amplifier

open Amplifier in
/-- A gain of `t-6` bits in a single `t+h+3` product block.
One can choose `h` to be the ceiling of the base-four logarithm of `2t`. -/
theorem gap_amplifier (t h : ℕ) (_ht : 1 ≤ t) (hle : h ≤ t) (hh : 2*t ≤ 4^h) :
    ∃ p, Feasible (t+h+3) p ∧ Moves p ((2:ℝ)^(2*t))⁻¹ ((2:ℝ)^(t+6))⁻¹ := by
  simpa using scaled_block t h hle hh (a := 1) (by norm_num) le_rfl

end SignBudget
