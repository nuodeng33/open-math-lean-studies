import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option autoImplicit false
open scoped unitInterval
noncomputable section
namespace Passage

/-! A family of planar paths from -1 to 1.  The first parameter is path
time.  The second is an external choice of tilt.  No regularity beyond
continuity and no restriction on the number of crossings is imposed. -/

theorem same_log {f g : I → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, Complex.exp (f t) = Complex.exp (g t)) (h₀ : f 0 = g 0) : f = g := by
  exact Complex.isCoveringMap_exp.eq_of_comp_eq hf hg
    (funext fun t => Subtype.ext (h t)) 0 h₀

theorem log_end (f g : I → ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, Complex.exp (g t) = f t)
    (hl : f 0 = -1) (hr : f 1 = 1) (h₀ : g 0 = Complex.log (-1))
    (k : ℂ) (hk : k ≠ 0) (hs : ∀ t, k * f t ∈ Complex.slitPlane) :
    g 1 = Complex.log k - Complex.log (-k) + Complex.log (-1) := by
  have ht (t : I) : f t ≠ 0 := by rw [← h]; exact Complex.exp_ne_zero _
  have eq : g = fun t => Complex.log (k * f t) - Complex.log (-k) + Complex.log (-1) := by
    refine same_log hg ((((continuous_const.mul hf).clog hs).sub continuous_const).add
      continuous_const) ?_ ?_
    · intro t
      rw [Complex.exp_add, Complex.exp_sub, h t, Complex.exp_log (mul_ne_zero hk (ht t)),
        Complex.exp_log (neg_ne_zero.mpr hk), Complex.exp_log (by norm_num : (-1 : ℂ) ≠ 0)]
      field_simp
    · simp [hl, h₀]
  simpa only [hr, mul_one] using congrFun eq 1

theorem must_meet_zero (f : I × I → ℂ) (hf : Continuous f)
    (hl : ∀ s, f (0,s) = -1) (hr : ∀ s, f (1,s) = 1)
    (h₀ : ∀ t, (f (t,0)).re = 0 → 0 < (f (t,0)).im)
    (h₁ : ∀ t, (f (t,1)).re = 0 → (f (t,1)).im < 0) :
    ∃ p, f p = 0 := by
  by_contra! hn
  let H : C(I × I, {z : ℂ // z ≠ 0}) := ⟨_, hf.subtype_mk hn⟩
  let l : C(I, ℂ) := ContinuousMap.const _ (Complex.log (-1))
  have hL : ∀ s : I, H (0,s) = (⟨_, Complex.exp_ne_zero (l s)⟩ : {z : ℂ // z ≠ 0}) := by
    intro s
    apply Subtype.ext
    change f (0,s) = Complex.exp (Complex.log (-1))
    rw [hl, Complex.exp_log (by norm_num : (-1 : ℂ) ≠ 0)]
  let g := Complex.isCoveringMap_exp.liftHomotopy H l hL
  have hE (p : I × I) : Complex.exp (g p) = f p :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H l hL) p)
  have hG (s : I) : g (0,s) = Complex.log (-1) :=
    Complex.isCoveringMap_exp.liftHomotopy_zero H l hL s
  have hC : (fun s : I => g (1,s)) = fun _ => g (1,0) := by
    refine same_log (g.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const (fun s => ?_) rfl
    rw [hE, hE, hr, hr]
  have hA (t : I) : -Complex.I * f (t,0) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases he : (f (t,0)).re = 0
    · left; simpa using h₀ t he
    · right; simpa using he
  have hB (t : I) : Complex.I * f (t,1) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases he : (f (t,1)).re = 0
    · left; simpa using h₁ t he
    · right; simpa using he
  have eg (s : I) := log_end (fun t => f (t,s)) (fun t => g (t,s))
    (hf.comp (continuous_id.prodMk continuous_const))
    (g.continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => hE (t,s)) (hl s) (hr s) (hG s)
  have eq := congrFun hC 1
  rw [eg 1 Complex.I Complex.I_ne_zero hB, eg 0 (-Complex.I) (neg_ne_zero.mpr
    Complex.I_ne_zero) hA, neg_neg, Complex.log_I, Complex.log_neg_I] at eq
  have eh := congrArg Complex.im eq
  simp at eh
  linarith [Real.pi_pos]

def F (e x y : ℝ) := (x^2+y^2-1)^2+y^2+e*y^3
def r (e : ℝ) := (Real.sqrt (9*e^2 + 32) - 3*e)/8
def H (e : ℝ) := F e 0 (r e)
def T (e : ℝ) := min (H e) (H (-e))
def J (e : ℝ) := -(1:ℝ)/9 ≤ e ∧ e ≤ 1/9

theorem neg_interval {e : ℝ} (h : J e) : J (-e) := by
  constructor <;> linarith [h.1,h.2]

theorem reflection (e x y : ℝ) : F e x (-y) = F (-e) x y := by
  unfold F
  ring

theorem critical (e : ℝ) : 4*(r e)^2 + 3*e*r e - 2 = 0 := by
  unfold r
  linarith only [Real.sq_sqrt (show 0 ≤ 9*e^2 + 32 by positivity)]

theorem bounds {e : ℝ} (h : J e) : 2/3 ≤ r e ∧ r e ≤ 3/4 := by
  have hq : -(1:ℝ)/9 ≤ e := h.1
  have hp : e ≤ 1/9 := h.2
  have nn : 0 ≤ r e := by
    unfold r
    have hrt := Real.sqrt_nonneg (9*e^2+32)
    have he := Real.sq_sqrt (show 0 ≤ 9*e^2+32 by positivity)
    have : 1 ≤ Real.sqrt (9*e^2+32) := by nlinarith [sq_nonneg e]
    linarith
  constructor
  · by_contra! ha
    have hv : 0 < 4*r e + 8/3 + 3*e := by linarith
    nlinarith only [critical e, hp, mul_pos (sub_pos.mpr ha) hv]
  · by_contra! ha
    have hv : 0 < 4*r e + 3 + 3*e := by linarith
    nlinarith only [critical e, hq, mul_pos (sub_pos.mpr ha) hv]

theorem positive_axis {e y : ℝ} (h : J e) (hy : 0 ≤ y) : H e ≤ F e 0 y := by
  have hpos : 0 ≤ 2*r e + e := by linarith [(bounds h).1,h.1]
  have hconst : 0 ≤ 3*(r e)^2 + 2*e*r e - 1 := by
    nlinarith only [critical e, sq_nonneg (r e)]
  have hf := mul_nonneg (sq_nonneg (y - r e)) (add_nonneg
    (add_nonneg (sq_nonneg y) (mul_nonneg hpos hy)) hconst)
  have hg := congrArg (fun v => (y-r e)*r e*v) (critical e)
  unfold H F
  linarith only [hg,hf]

theorem axis {e : ℝ} (he : J e) (y : ℝ) : T e ≤ F e 0 y := by
  rcases le_total 0 y with hy|hy
  · exact (min_le_left _ _).trans (positive_axis he hy)
  · have hp := positive_axis (neg_interval he) (neg_nonneg.mpr hy)
    rw [reflection, neg_neg] at hp
    exact (min_le_right _ _).trans hp

theorem monotone_term {e a y : ℝ} (he : J e) (hy : 0 ≤ y)
    (ha : y ≤ a) (hb : a ≤ 1) : y^2 + e*y^3 ≤ a^2 + e*a^3 := by
  have h0 := hy.trans ha
  have h1 := ha.trans hb
  have h2 : 0 ≤ a^2 + a*y + y^2 := by positivity
  have h3 : 0 ≤ a + y + e*(a^2 + a*y + y^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right he.1 h2, hy,h0,
      mul_le_mul_of_nonneg_left hb h0, mul_le_mul_of_nonneg_left hb hy,
      mul_le_mul_of_nonneg_left h1 hy]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) h3]

theorem semicircle_cost {e x a : ℝ} (he : J e)
    (hx : -1 ≤ x ∧ x ≤ 1) (ha : 0 ≤ a) (hb : a ≤ 1) :
    F e x (Real.sqrt (a^2 - x^2)) ≤ F e 0 a := by
  by_cases h : 0 ≤ a^2 - x^2
  · have hs := Real.sq_sqrt h
    have hs' : Real.sqrt (a^2-x^2) ≤ a := by nlinarith [sq_nonneg x]
    have hi := monotone_term he (Real.sqrt_nonneg _) hs' hb
    unfold F
    rw [hs] at hi ⊢
    linarith only [hi]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
    have ht := monotone_term he le_rfl ha hb
    have h2 : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    have h3 : 0 ≤ 2-a^2-x^2 := by linarith
    unfold F
    linarith only [ht,mul_nonneg (show 0 ≤ x^2-a^2 by linarith) h3]

theorem end_lo : H (-1/9) = 181/256 := by
  have h : r (-1/9) = 3/4 := by
    unfold r
    rw [show 9*((-1:ℝ)/9)^2 + 32 = (17/3)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 17/3)]
    norm_num
  unfold H F
  rw [h]
  norm_num

theorem end_hi : H (1/9) = 191/243 := by
  have h : r (1/9) = 2/3 := by
    unfold r
    rw [show 9*((1:ℝ)/9)^2 + 32 = (17/3)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 17/3)]
    norm_num
  unfold H F
  rw [h]
  norm_num

theorem ordered {a b : ℝ} (ha : J a) (hb : J b) (h : a ≤ b) : H a ≤ H b := by
  apply (positive_axis ha (show 0 ≤ r b by linarith [(bounds hb).1])).trans
  unfold H F
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg
    (show 0 ≤ r b by linarith [(bounds hb).1]) 3)]

theorem extreme {e : ℝ} (h : J e) : 181/256 ≤ H e ∧ H e ≤ 191/243 := by
  rw [← end_lo, ← end_hi]
  exact ⟨ordered (by constructor <;> norm_num) h h.1,
    ordered h (by constructor <;> norm_num) h.2⟩

theorem middle : H 0 = 3/4 := by
  have h : r 0 ^ 2 = 1/2 := by linarith only [critical 0]
  unfold H F
  rw [h]
  norm_num

/-- The index s gives the tilt (2s-1)/9. For a fixed s, the path is indexed by t. -/
def tilt (s : I) : ℝ := (2*(s:ℝ)-1)/9

theorem tilt_range (s : I) : J (tilt s) := by
  unfold tilt
  constructor <;> linarith [s.property.1,s.property.2]

@[simp] theorem tilt_zero : tilt 0 = -1/9 := by simp [tilt]
@[simp] theorem tilt_one : tilt 1 = 1/9 := by norm_num [tilt]

structure MenuItem where
  x : I × I → ℝ
  y : I × I → ℝ
  hx : Continuous x
  hy : Continuous y
  xl : ∀ s, x (0,s) = -1
  xr : ∀ s, x (1,s) = 1
  yl : ∀ s, y (0,s) = 0
  yr : ∀ s, y (1,s) = 0

def cost (P : MenuItem) (t s : I) : ℝ := F (tilt s) (P.x (t,s)) (P.y (t,s))

def priced (P : MenuItem) (s : I) (B : ℝ) := ∀ t, cost P t s ≤ B

def center (t : I) : ℝ := 2*(t:ℝ)-1

theorem endpoints {e : ℝ} (h : J e) (t : I) (ht : t = 0 ∨ t = 1) :
    Real.sqrt ((r e)^2-(center t)^2) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  suffices (r e)^2 ≤ 1 by
    rcases ht with rfl|rfl <;> norm_num [center] at * <;> assumption
  nlinarith [(bounds h).1,(bounds h).2]

def arc (v : I → ℝ) (hv : Continuous v) (hr : ∀ s, J (v s)) : MenuItem where
  x p := center p.1
  y p := Real.sqrt ((r (v p.2))^2 - (center p.1)^2)
  hx := by unfold center; fun_prop
  hy := by unfold center r; fun_prop
  xl := by intro s; norm_num [center]
  xr := by intro s; norm_num [center]
  yl s := endpoints (hr s) _ (.inl rfl)
  yr s := endpoints (hr s) _ (.inr rfl)

def upper := arc tilt (by unfold tilt; fun_prop) tilt_range

def lower : MenuItem :=
  let P := arc (fun s => -tilt s) (by unfold tilt; fun_prop)
    (fun s => neg_interval (tilt_range s))
  { P with
    y := fun p => -P.y p
    hy := P.hy.neg
    yl := by intro s; simp only [P.yl, neg_zero]
    yr := by intro s; simp only [P.yr, neg_zero] }

theorem arc_cost {e : ℝ} (h : J e) (t : I) :
    F e (center t) (Real.sqrt ((r e)^2 - (center t)^2)) ≤ H e := by
  apply semicircle_cost h
  · unfold center
    constructor <;> linarith [t.property.1,t.property.2]
  · linarith [(bounds h).1]
  · linarith [(bounds h).2]

theorem high_arc (s : I) : priced upper s (H (tilt s)) :=
  fun t => arc_cost (tilt_range s) t

theorem low_arc (s : I) : priced lower s (H (-tilt s)) := by
  intro t
  change F (tilt s) (center t) (-Real.sqrt ((r (-tilt s))^2 - (center t)^2)) ≤ _
  rw [reflection]
  exact arc_cost (neg_interval (tilt_range s)) t

theorem any_slice {e B : ℝ} (he : J e) (x y : I → ℝ) (hx : Continuous x)
    (hl : x 0 = -1) (hr : x 1 = 1) (hb : ∀ t, F e (x t) (y t) ≤ B) :
    T e ≤ B := by
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 hx
    (by rw [hl,hr]; norm_num : (0:ℝ) ∈ Set.Icc (x 0) (x 1))
  have h := hb t
  rw [ht] at h
  exact (axis he _).trans h

theorem lower_slice {B : ℝ} (P : MenuItem) (s : I) (h : priced P s B) :
    T (tilt s) ≤ B :=
  any_slice (tilt_range s) (fun t => P.x (t,s)) (fun t => P.y (t,s))
    (P.hx.comp (continuous_id.prodMk continuous_const)) (P.xl s) (P.xr s) h

theorem two_suffice (s : I) (B : ℝ) :
    (priced upper s B ∨ priced lower s B) ↔ T (tilt s) ≤ B := by
  constructor
  · rintro (h|h)
    · exact lower_slice _ s h
    · exact lower_slice _ s h
  · intro h
    rcases min_le_iff.mp h with hb|hb
    · exact .inl (fun t => (high_arc s t).trans hb)
    · exact .inr (fun t => (low_arc s t).trans hb)

theorem best_of_two (B : ℝ) :
    (∀ s, priced upper s B ∨ priced lower s B) ↔ 3/4 ≤ B := by
  constructor
  · intro h
    let m : I := ⟨1/2, by constructor <;> norm_num⟩
    have h₀ : tilt m = 0 := by unfold tilt; dsimp [m]; norm_num
    have ha := (two_suffice m B).mp (h m)
    simpa [h₀,T,middle] using ha
  · intro h s
    apply (two_suffice s B).mpr
    rw [← middle] at h
    rcases le_total (tilt s) 0 with hs|hs
    · exact min_le_of_left_le ((ordered (tilt_range s) (by constructor <;> norm_num) hs).trans h)
    · exact min_le_of_right_le ((ordered (neg_interval (tilt_range s))
        (by constructor <;> norm_num) (neg_nonpos.mpr hs)).trans h)

/-- If both opposite tilts are served strictly below the upper barrier,
a route through the origin is unavoidable somewhere in the family. -/
theorem switch_point (P : MenuItem)
    (h₀ : ∀ t, cost P t 0 < 191/243) (h₁ : ∀ t, cost P t 1 < 191/243) :
    ∃ p, P.x p = 0 ∧ P.y p = 0 := by
  let f : I × I → ℂ := fun p => ↑(P.x p) + ↑(P.y p) * Complex.I
  have hf : Continuous f := (Complex.continuous_ofReal.comp P.hx).add
    ((Complex.continuous_ofReal.comp P.hy).mul continuous_const)
  have hl : ∀ s, f (0,s) = -1 := by intro s; simp [f,P.xl,P.yl]
  have hr : ∀ s, f (1,s) = 1 := by intro s; simp [f,P.xr,P.yr]
  have hp (t : I) (h : (f (t,0)).re = 0) : 0 < (f (t,0)).im := by
    simp [f] at h ⊢
    have hb := h₀ t
    rw [cost, tilt_zero, h, ← end_hi] at hb
    by_contra! hy
    have ha := positive_axis (e := 1/9) (by constructor <;> norm_num) (neg_nonneg.mpr hy)
    rw [reflection, ← neg_div] at ha
    exact (not_lt_of_ge ha) hb
  have hn (t : I) (h : (f (t,1)).re = 0) : (f (t,1)).im < 0 := by
    simp [f] at h ⊢
    have hb := h₁ t
    rw [cost, tilt_one, h, ← end_hi] at hb
    exact lt_of_not_ge (fun hy => (not_lt_of_ge
      (positive_axis (e := 1/9) (by constructor <;> norm_num) hy)) hb)
  obtain ⟨p,hp⟩ := must_meet_zero f hf hl hr hp hn
  exact ⟨p,by simpa [f] using congrArg Complex.re hp,
    by simpa [f] using congrArg Complex.im hp⟩

theorem uniform_lower (P : MenuItem) {B : ℝ} (hb : ∀ s, priced P s B) :
    191/243 ≤ B := by
  by_contra! hh
  obtain ⟨⟨t,s⟩,hx,hy⟩ := switch_point P (fun t => lt_of_le_of_lt (hb 0 t) hh)
    (fun t => lt_of_le_of_lt (hb 1 t) hh)
  have h := hb s t
  unfold cost F at h
  rw [hx,hy] at h
  linarith

theorem uniform_minimum (B : ℝ) :
    (∃ P : MenuItem, ∀ s, priced P s B) ↔ 191/243 ≤ B := by
  constructor
  · rintro ⟨P,h⟩
    exact uniform_lower P h
  · intro h
    exact ⟨upper, fun s t => (high_arc s t).trans ((extreme (tilt_range s)).2.trans h)⟩

theorem additive_error (D : ℝ) :
    (∃ P : MenuItem, ∀ s, priced P s (T (tilt s) + D)) ↔ 4913/62208 ≤ D := by
  constructor
  · rintro ⟨P,h⟩
    by_contra! he
    have h₀ (t : I) : cost P t 0 < 191/243 := by
      have hb := h 0 t
      rw [tilt_zero,T, end_lo, neg_div, neg_neg, end_hi] at hb
      linarith [min_le_left ((181:ℝ)/256) (191/243)]
    have h₁ (t : I) : cost P t 1 < 191/243 := by
      have hb := h 1 t
      rw [tilt_one,T,end_hi, ← neg_div, end_lo] at hb
      linarith [min_le_right ((191:ℝ)/243) (181/256)]
    obtain ⟨⟨t,s⟩,hx,hy⟩ := switch_point P h₀ h₁
    have hb := h s t
    unfold cost F at hb
    rw [hx,hy] at hb
    have ht : T (tilt s) ≤ 191/243 :=
      min_le_of_left_le (extreme (tilt_range s)).2
    linarith
  · intro h
    refine ⟨upper, fun s t => (high_arc s t).trans ?_⟩
    have hl : 181/256 ≤ T (tilt s) := le_min (extreme (tilt_range s)).1
      (extreme (neg_interval (tilt_range s))).1
    linarith [(extreme (tilt_range s)).2]

theorem no_continuous_winner :
    ¬ ∃ P : MenuItem, ∀ s, priced P s (T (tilt s)) := by
  rintro ⟨P,hP⟩
  have := (additive_error 0).mp ⟨P, fun s => by simpa using hP s⟩
  norm_num at this


def change : MenuItem where
  x p := center p.1
  y p := (1-2*(p.2:ℝ))*upper.y (p.1,0)
  hx := by unfold center; fun_prop
  hy := by
    have hu := upper.hy
    have hv : Continuous (fun p : I × I => (1:ℝ) - 2*(p.2:ℝ)) := by fun_prop
    exact hv.mul (hu.comp (continuous_fst.prodMk continuous_const))
  xl := by intro s; norm_num [center]
  xr := by intro s; norm_num [center]
  yl := by intro s; simp only [upper.yl,mul_zero]
  yr := by intro s; simp only [upper.yr,mul_zero]

theorem change_bound (s : I) : priced change s 1 := by
  intro t
  let x := center t
  let a := r (tilt 0)
  let h := Real.sqrt (a^2-x^2)
  let b := 1-2*(s:ℝ)
  let y := b*h
  have hx : x^2 ≤ 1 := by unfold x center; nlinarith [t.property.1,t.property.2]
  have hb : b^2 ≤ 1 := by unfold b; nlinarith [s.property.1,s.property.2]
  have hy : y^2 ≤ h^2 := by
    unfold y
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hb
  have harr : a^2 ≤ 1 := by
    have hh := bounds (tilt_range 0)
    unfold a
    nlinarith [hh.1,hh.2]
  have hr : x^2 + y^2 ≤ 1 := by
    unfold h at hy
    rcases le_total 0 (a^2-x^2) with hr|hr
    · rw [Real.sq_sqrt hr] at hy
      linarith
    · rw [Real.sqrt_eq_zero_of_nonpos hr] at hy
      linarith
  have hm : tilt s * y ≤ 0 := by
    have hh : 0 ≤ h := Real.sqrt_nonneg _
    rw [show tilt s = -b/9 by unfold tilt b; ring]
    unfold y
    linarith only [mul_nonneg (sq_nonneg b) hh]
  change F (tilt s) x y ≤ 1
  unfold F
  linarith only [mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg y),sq_nonneg x,
    mul_nonneg (by positivity : 0 ≤ x^2+y^2) (sub_nonneg.mpr hr)]

theorem change_at_zero : priced change 0 (181/256) := by
  intro t
  have h := high_arc 0 t
  rw [tilt_zero, end_lo] at h
  change F (tilt 0) (center t) ((1 - 2*((0:I):ℝ)) * upper.y (t,0)) ≤ _
  rw [show ((0:I):ℝ) = 0 by rfl,mul_zero,sub_zero,one_mul]
  exact h

theorem change_at_one : priced change 1 (181/256) := by
  intro t
  have h := high_arc 0 t
  unfold cost at h
  rw [tilt_zero, end_lo] at h
  change F (tilt 1) (center t) ((1 - 2*((1:I):ℝ)) * upper.y (t,0)) ≤ _
  rw [show ((1:I):ℝ) = 1 by rfl,show (1:ℝ)-2*1 = -1 by norm_num,neg_one_mul,
    reflection, tilt_one,←neg_div]
  exact h

theorem budget_pair (B D : ℝ) :
    (∃ P : MenuItem, (∀ s, priced P s B) ∧ priced P 0 D ∧ priced P 1 D) ↔
      181/256 ≤ D ∧ 191/243 ≤ B ∧ (191/243 ≤ D ∨ 1 ≤ B) := by
  constructor
  · rintro ⟨P,h,h₀,h₁⟩
    have hh := lower_slice _ _ h₀
    rw [tilt_zero,T,end_lo,neg_div,neg_neg,end_hi,min_eq_left (by norm_num)] at hh
    refine ⟨hh,uniform_lower P h,?_⟩
    rcases le_or_gt (191/243) D with hp|hp
    · exact .inl hp
    right
    obtain ⟨⟨t,s⟩,hx,hy⟩ := switch_point P (fun t => lt_of_le_of_lt (h₀ t) hp)
      (fun t => lt_of_le_of_lt (h₁ t) hp)
    have ha := h s t
    unfold cost F at ha
    rw [hx,hy] at ha
    linarith
  · rintro ⟨hD,hB,h|h⟩
    · have ha (s : I) : priced upper s (191/243) :=
        fun t => (high_arc s t).trans (extreme (tilt_range s)).2
      exact ⟨upper,fun s t => (ha s t).trans hB,fun t => (ha 0 t).trans h,
        fun t => (ha 1 t).trans h⟩
    · exact ⟨change,fun s t => (change_bound s t).trans h,fun t =>
        (change_at_zero t).trans hD,fun t => (change_at_one t).trans hD⟩

end Passage
