module

public import Ch6Upper.Real67Core
public import Ch6Upper.BoxAnalyticInverse
public import RealDegrees.Box
public import Spectra.Spectrum
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Arithmetic & Register-Semantics Soundness for `REAL-SPECTRA-67`

Proves:
1. Outward-rounded interval soundness on `2^-174 ℤ` (`I174.Mem`, `iMul_mem`, `iMag_abs_le`)
   and 224-bit midpoint-radius ball soundness (`B224.Mem`, `b224Add_mem`, `b224Sub_mem`,
   `b224ContainsZero_of_zero`, `b224Abs_le`).
2. First-order vector-jet enclosure soundness (`Jet174.Valid`) over `Box72 n = {u | ‖u‖ ≤ 2^-72}`
   with analyticity and exact Fréchet partial-derivative containment.
3. Exact polynomial & `Computes (inputs ℝ)` semantics of the reduced-register evaluator
   `runForward174` (`W_{a+b} = P - ∑_{d ∈ old} ([X^d] P) W_d`), establishing pivot triangularity,
   monicity, degree bounds, and membership in the `m`-gate computation space.
-/

@[expose] public section

namespace Ch6Upper.Real67

open MultiplicationBudget MatrixCertificates.Dyadic Polynomial
open Ch6Upper.BoxInverse

noncomputable section

/-! ### 0. Tiny `List.Forall₂` Helpers -/

private lemma forall₂_take {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (k : ℕ) :
    List.Forall₂ R (xs.take k) (ys.take k) := by
  induction h generalizing k with
  | nil => simp
  | cons hx _ ih =>
    cases k with
    | zero => simp
    | succ k => exact .cons hx (ih k)

private lemma forall₂_append {α β : Type*} {R : α → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (h1 : List.Forall₂ R xs1 ys1) (h2 : List.Forall₂ R xs2 ys2) :
    List.Forall₂ R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons hx _ ih => exact .cons hx ih

private lemma forall₂_reverse {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    List.Forall₂ R xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih =>
    simp only [List.reverse_cons]
    exact forall₂_append ih (.cons hx .nil)

/-! ### 1. `2^-174 ℤ` Interval Soundness (`I174`) -/

def S174R : ℝ := (2 : ℝ) ^ (174 : ℕ)
def RAD102R : ℝ := (2 : ℝ) ^ (102 : ℕ)
def δ72 : ℝ := RAD102R / S174R

lemma S174R_pos : 0 < S174R := by unfold S174R; positivity
lemma S174R_ne_zero : S174R ≠ 0 := ne_of_gt S174R_pos
lemma δ72_pos : 0 < δ72 := by unfold δ72 RAD102R S174R; positivity

lemma S174_cast : (S174 : ℝ) = S174R := by
  unfold S174 S174R
  norm_num

lemma RAD102_cast : (RAD102 : ℝ) = RAD102R := by
  unfold RAD102 RAD102R
  norm_num

def I174.Mem (a : I174) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x * S174R ∧ x * S174R ≤ (a.hi : ℝ)

lemma iZero_mem : iZero.Mem 0 := by
  simp [I174.Mem, iZero]

lemma iOne_mem : iOne.Mem 1 := by
  simp [I174.Mem, iOne, S174_cast]

lemma iPoint_mem (c : Int) : (iPoint c).Mem ((c : ℝ) / S174R) := by
  simp [I174.Mem, iPoint, div_mul_cancel₀ _ S174R_ne_zero]

lemma mem_of_beq_iZero {a : I174} {x : ℝ} (hbeq : (a == iZero) = true) (hm : a.Mem x) : x = 0 := by
  have ha : a = iZero := of_decide_eq_true hbeq
  subst ha
  have h1 : (0 : ℝ) ≤ x * S174R := by simpa [iZero] using hm.1
  have h2 : x * S174R ≤ 0 := by simpa [iZero] using hm.2
  have h3 : x * S174R = 0 := le_antisymm h2 h1
  exact (mul_eq_zero.mp h3).resolve_right S174R_ne_zero

lemma mem_of_beq_iOne {a : I174} {x : ℝ} (hbeq : (a == iOne) = true) (hm : a.Mem x) : x = 1 := by
  have ha : a = iOne := of_decide_eq_true hbeq
  subst ha
  have h1 : S174R ≤ x * S174R := by simpa [iOne, S174_cast] using hm.1
  have h2 : x * S174R ≤ S174R := by simpa [iOne, S174_cast] using hm.2
  have h3 : x * S174R = 1 * S174R := by linarith
  exact mul_right_cancel₀ S174R_ne_zero h3

lemma iPlus_mem {a b : I174} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (iPlus a b).Mem (x + y) := by
  unfold I174.Mem iPlus at *
  push_cast
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma iNeg_mem {a : I174} {x : ℝ} (ha : a.Mem x) : (iNeg a).Mem (-x) := by
  unfold I174.Mem iNeg at *
  push_cast
  constructor <;> linarith [ha.1, ha.2]

lemma iSub_mem {a b : I174} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (iSub a b).Mem (x - y) := by
  unfold I174.Mem iSub at *
  push_cast
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma bilinear_four_corners {a1 a2 b1 b2 u v : ℝ}
    (hu1 : a1 ≤ u) (hu2 : u ≤ a2) (hv1 : b1 ≤ v) (hv2 : v ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ u * v ∧
      u * v ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  let m := min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2))
  let M := max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2))
  have hm11 : m ≤ a1 * b1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm12 : m ≤ a1 * b2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm21 : m ≤ a2 * b1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm22 : m ≤ a2 * b2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM11 : a1 * b1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM12 : a1 * b2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM21 : a2 * b1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM22 : a2 * b2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · by_cases hu : 0 ≤ u
    · have h1 : u * b1 ≤ u * v := mul_le_mul_of_nonneg_left hv1 hu
      by_cases hb1 : 0 ≤ b1
      · exact le_trans hm11 (le_trans (mul_le_mul_of_nonneg_right hu1 hb1) h1)
      · have hb1' : b1 ≤ 0 := le_of_lt (not_le.mp hb1)
        exact le_trans hm21 (le_trans (mul_le_mul_of_nonpos_right hu2 hb1') h1)
    · have hu' : u ≤ 0 := le_of_lt (not_le.mp hu)
      have h1 : u * b2 ≤ u * v := mul_le_mul_of_nonpos_left hv2 hu'
      by_cases hb2 : 0 ≤ b2
      · exact le_trans hm12 (le_trans (mul_le_mul_of_nonneg_right hu1 hb2) h1)
      · have hb2' : b2 ≤ 0 := le_of_lt (not_le.mp hb2)
        exact le_trans hm22 (le_trans (mul_le_mul_of_nonpos_right hu2 hb2') h1)
  · by_cases hu : 0 ≤ u
    · have h1 : u * v ≤ u * b2 := mul_le_mul_of_nonneg_left hv2 hu
      by_cases hb2 : 0 ≤ b2
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hu2 hb2) hM22)
      · have hb2' : b2 ≤ 0 := le_of_lt (not_le.mp hb2)
        exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_right hu1 hb2') hM12)
    · have hu' : u ≤ 0 := le_of_lt (not_le.mp hu)
      have h1 : u * v ≤ u * b1 := mul_le_mul_of_nonpos_left hv1 hu'
      by_cases hb1 : 0 ≤ b1
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hu2 hb1) hM21)
      · have hb1' : b1 ≤ 0 := le_of_lt (not_le.mp hb1)
        exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_right hu1 hb1') hM11)

lemma iMul_mem {a b : I174} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (iMul a b).Mem (x * y) := by
  unfold iMul
  by_cases hz : (a == iZero || b == iZero) = true
  · simp only [hz, ↓reduceIte]
    rcases Bool.or_eq_true_iff.mp hz with hza | hzb
    · rw [mem_of_beq_iZero hza ha, zero_mul]; exact iZero_mem
    · rw [mem_of_beq_iZero hzb hb, mul_zero]; exact iZero_mem
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases ho1 : (a == iOne) = true
    · simp only [ho1, ↓reduceIte]
      rw [mem_of_beq_iOne ho1 ha, one_mul]; exact hb
    · simp only [ho1, Bool.false_eq_true, ↓reduceIte]
      by_cases ho2 : (b == iOne) = true
      · simp only [ho2, ↓reduceIte]
        rw [mem_of_beq_iOne ho2 hb, mul_one]; exact ha
      · simp only [ho2, Bool.false_eq_true, ↓reduceIte]
        have hSpos : (0 : Int) < S174 := by unfold S174; positivity
        let p1 : Int := a.lo * b.lo
        let p2 : Int := a.lo * b.hi
        let p3 : Int := a.hi * b.lo
        let p4 : Int := a.hi * b.hi
        let mn : Int := min (min p1 p2) (min p3 p4)
        let mx : Int := max (max p1 p2) (max p3 p4)
        have hcorners := bilinear_four_corners ha.1 ha.2 hb.1 hb.2
        have hmn_cast : (mn : ℝ) = min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
            (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) := by
          dsimp [mn, p1, p2, p3, p4]; push_cast; rfl
        have hmx_cast : (mx : ℝ) = max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
            (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) := by
          dsimp [mx, p1, p2, p3, p4]; push_cast; rfl
        have hlo_int : (mn / S174) * S174 ≤ mn := Int.ediv_mul_le mn (ne_of_gt hSpos)
        have hhi_int : ((-mx) / S174) * S174 ≤ -mx := Int.ediv_mul_le (-mx) (ne_of_gt hSpos)
        have hlo_r : ((mn / S174 : Int) : ℝ) * S174R ≤ (mn : ℝ) := by
          rw [← S174_cast]; exact_mod_cast hlo_int
        have hhi_r : (mx : ℝ) ≤ ((-((-mx) / S174) : Int) : ℝ) * S174R := by
          have : (mx : ℝ) ≤ -((( (-mx) / S174 : Int) : ℝ) * (S174 : ℝ)) := by
            have h1 : (((-mx) / S174 : Int) : ℝ) * (S174 : ℝ) ≤ (-mx : ℝ) := by
              exact_mod_cast hhi_int
            linarith
          rw [S174_cast] at this
          push_cast
          linarith
        have hprod : (x * S174R) * (y * S174R) = (x * y * S174R) * S174R := by ring
        have h1 : ((mn / S174 : Int) : ℝ) * S174R ≤ (x * y * S174R) * S174R := by
          linarith [hlo_r, hcorners.1, hmn_cast, hprod]
        have h2 : (x * y * S174R) * S174R ≤ ((-((-mx) / S174) : Int) : ℝ) * S174R := by
          linarith [hhi_r, hcorners.2, hmx_cast, hprod]
        exact ⟨le_of_mul_le_mul_right h1 S174R_pos, le_of_mul_le_mul_right h2 S174R_pos⟩

lemma iMag_abs_le {a : I174} {x : ℝ} (ha : a.Mem x) :
    |x| * S174R ≤ (iMag a : ℝ) := by
  have h1 : |x * S174R| = |x| * S174R := by
    rw [abs_mul, abs_of_pos S174R_pos]
  rw [← h1, abs_le]
  have hlo_int : -iMag a ≤ a.lo := by
    unfold iMag
    have h1 : -(a.lo.natAbs : Int) ≤ a.lo := neg_le_of_abs_le (by simp)
    have h2 : (a.lo.natAbs : Int) ≤ max (a.lo.natAbs : Int) (a.hi.natAbs : Int) := le_max_left _ _
    omega
  have hhi_int : a.hi ≤ iMag a := by
    unfold iMag
    have h1 : a.hi ≤ (a.hi.natAbs : Int) := le_of_abs_le (by simp)
    have h2 : (a.hi.natAbs : Int) ≤ max (a.lo.natAbs : Int) (a.hi.natAbs : Int) := le_max_right _ _
    omega
  have hlor : -(iMag a : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo_int
  have hhir : (a.hi : ℝ) ≤ (iMag a : ℝ) := by exact_mod_cast hhi_int
  constructor <;> linarith [ha.1, ha.2]

/-! ### 2. 224-Bit Midpoint-Radius Ball Soundness (`B224` for `real67_adjoint.py`) -/

def U224R : ℝ := (2 : ℝ) ^ (224 : ℕ)

lemma U224R_pos : 0 < U224R := by unfold U224R; positivity
lemma U224_cast : (U224 : ℝ) = U224R := by unfold U224 U224R; norm_num

def B224.Mem (a : B224) (x : ℝ) : Prop :=
  0 ≤ a.r ∧ |x * U224R - (a.c : ℝ)| ≤ (a.r : ℝ)

lemma b224Zero_mem : b224Zero.Mem 0 := by simp [B224.Mem, b224Zero]

lemma b224One_mem : b224One.Mem 1 := by simp [B224.Mem, b224One, U224_cast]

lemma b224Add_mem {a b : B224} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (b224Add a b).Mem (x + y) := by
  refine ⟨add_nonneg ha.1 hb.1, ?_⟩
  unfold b224Add; push_cast
  have h : (x + y) * U224R - ((a.c : ℝ) + b.c) = (x * U224R - a.c) + (y * U224R - b.c) := by ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add ha.2 hb.2)

lemma b224Sub_mem {a b : B224} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (b224Sub a b).Mem (x - y) := by
  refine ⟨add_nonneg ha.1 hb.1, ?_⟩
  unfold b224Sub; push_cast
  have h : (x - y) * U224R - ((a.c : ℝ) - b.c) = (x * U224R - a.c) - (y * U224R - b.c) := by ring
  rw [h]
  exact (abs_sub _ _).trans (add_le_add ha.2 hb.2)

lemma b224ContainsZero_of_zero {a : B224} (ha : a.Mem 0) : b224ContainsZero a = true := by
  unfold b224ContainsZero
  rw [decide_eq_true_iff]
  have h : |(a.c : ℝ)| ≤ (a.r : ℝ) := by simpa using ha.2
  have hc : |(a.c : ℝ)| = ((a.c.natAbs : Int) : ℝ) := by simp
  rw [hc] at h
  exact_mod_cast h

lemma b224Abs_le {a : B224} {x : ℝ} (ha : a.Mem x) :
    |x| * U224R ≤ (b224Abs a : ℝ) := by
  have h1 : |x * U224R| = |x| * U224R := by rw [abs_mul, abs_of_pos U224R_pos]
  rw [← h1]
  have htri : |x * U224R| ≤ |(a.c : ℝ)| + |x * U224R - (a.c : ℝ)| := by
    have : x * U224R = (a.c : ℝ) + (x * U224R - (a.c : ℝ)) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  unfold b224Abs; push_cast
  have hc : |(a.c : ℝ)| = (a.c.natAbs : ℝ) := by simp
  linarith [ha.2, htri, hc]

/-! ### 3. Vector-Jet Enclosure Soundness (`Jet174.Valid`) -/

def Box72 (n : ℕ) : Set (VecN n) := {u | ‖u‖ ≤ δ72}

def gradEntry (g : List I174) (k : ℕ) : I174 :=
  g[k]?.getD iZero

lemma padGrad174_getD (n k : ℕ) (hk : k < n) (g : List I174) :
    (padGrad174 n g)[k]?.getD iZero = gradEntry g k := by
  induction n generalizing k g with
  | zero => omega
  | succ n ih =>
    cases g with
    | nil =>
      cases k with
      | zero => simp [padGrad174, gradEntry]
      | succ k =>
        simp only [padGrad174, List.getElem?_cons_succ]
        rw [ih k (by omega) []]
        simp [gradEntry]
    | cons x xs =>
      cases k with
      | zero => simp [padGrad174, gradEntry]
      | succ k =>
        simp only [padGrad174, List.getElem?_cons_succ]
        rw [ih k (by omega) xs]
        simp [gradEntry]

lemma gradEntry_g174Add (g1 g2 : List I174) (k : ℕ) :
    (∀ x y, (gradEntry g1 k).Mem x → (gradEntry g2 k).Mem y →
      (gradEntry (g174Add g1 g2) k).Mem (x + y)) := by
  induction g1 generalizing g2 k with
  | nil =>
    intro x y hx hy
    have hx0 : x = 0 := mem_of_beq_iZero (by simp [gradEntry]) hx
    subst hx0; rw [zero_add]; simpa [g174Add] using hy
  | cons a as ih =>
    cases g2 with
    | nil =>
      intro x y hx hy
      have hy0 : y = 0 := mem_of_beq_iZero (by simp [gradEntry]) hy
      subst hy0; rw [add_zero]; simpa [g174Add] using hx
    | cons b bs =>
      cases k with
      | zero =>
        intro x y hx hy
        simp only [g174Add, gradEntry, List.getElem?_cons_zero, Option.getD_some] at hx hy ⊢
        exact iPlus_mem hx hy
      | succ k =>
        intro x y hx hy
        simp only [g174Add, gradEntry, List.getElem?_cons_succ] at hx hy ⊢
        exact ih bs k x y hx hy

lemma gradEntry_g174Neg (g : List I174) (k : ℕ) :
    ∀ x, (gradEntry g k).Mem x → (gradEntry (g174Neg g) k).Mem (-x) := by
  induction g generalizing k with
  | nil =>
    intro x hx
    have hx0 : x = 0 := mem_of_beq_iZero (by simp [gradEntry]) hx
    subst hx0; simp [g174Neg, gradEntry, iZero_mem]
  | cons a as ih =>
    cases k with
    | zero =>
      intro x hx
      simp only [g174Neg, List.map, gradEntry, List.getElem?_cons_zero, Option.getD_some] at hx ⊢
      exact iNeg_mem hx
    | succ k =>
      intro x hx
      simp only [g174Neg, List.map, gradEntry, List.getElem?_cons_succ] at hx ⊢
      exact ih k x hx

lemma gradEntry_g174Scale (c : I174) (g : List I174) (k : ℕ) :
    ∀ y z, c.Mem y → (gradEntry g k).Mem z → (gradEntry (g174Scale c g) k).Mem (y * z) := by
  intro y z hy hz
  unfold g174Scale
  by_cases hc0 : (c == iZero) = true
  · simp only [hc0, ↓reduceIte, gradEntry, List.getElem?_nil, Option.getD_none]
    rw [mem_of_beq_iZero hc0 hy, zero_mul]
    exact iZero_mem
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    by_cases hc1 : (c == iOne) = true
    · simp only [hc1, ↓reduceIte]
      rw [mem_of_beq_iOne hc1 hy, one_mul]
      exact hz
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      induction g generalizing k with
      | nil =>
        have hz0 : z = 0 := mem_of_beq_iZero (by simp [gradEntry]) hz
        subst hz0; rw [mul_zero]; simp [gradEntry, iZero_mem]
      | cons a as ih =>
        cases k with
        | zero =>
          simp only [List.map, gradEntry, List.getElem?_cons_zero, Option.getD_some] at hz ⊢
          exact iMul_mem hy hz
        | succ k =>
          simp only [List.map, gradEntry, List.getElem?_cons_succ] at hz ⊢
          exact ih k hz

lemma gradEntry_unitGrad174 (idx k : ℕ) :
    gradEntry (unitGrad174 idx) k = if k = idx then iOne else iZero := by
  induction idx generalizing k with
  | zero =>
    cases k with
    | zero => simp [unitGrad174, gradEntry]
    | succ k => simp [unitGrad174, gradEntry]
  | succ idx ih =>
    cases k with
    | zero => simp [unitGrad174, gradEntry]
    | succ k =>
      simp only [unitGrad174, gradEntry, List.getElem?_cons_succ]
      simpa [gradEntry] using ih k

structure Jet174.Valid (n : ℕ) (J : Jet174) (φ : VecN n → ℝ) : Prop where
  an : ∀ u, AnalyticAt ℝ φ u
  cMem : J.cVal.Mem (φ 0)
  bMem : ∀ u ∈ Box72 n, J.bVal.Mem (φ u)
  gMem : ∀ u ∈ Box72 n, ∀ k : Fin n, (gradEntry J.bGrad k.val).Mem (fderiv ℝ φ u (Pi.single k 1))

lemma j174Zero_valid (n : ℕ) : Jet174.Valid n j174Zero (fun _ => 0) where
  an := fun _ => analyticAt_const
  cMem := iZero_mem
  bMem := fun _ _ => iZero_mem
  gMem := fun _ _ _ => by simp [j174Zero, gradEntry, iZero_mem]

lemma j174One_valid (n : ℕ) : Jet174.Valid n j174One (fun _ => 1) where
  an := fun _ => analyticAt_const
  cMem := iOne_mem
  bMem := fun _ _ => iOne_mem
  gMem := fun _ _ _ => by simp [j174One, gradEntry, iZero_mem]

lemma j174Add_valid {n : ℕ} {J1 J2 : Jet174} {φ1 φ2 : VecN n → ℝ}
    (h1 : Jet174.Valid n J1 φ1) (h2 : Jet174.Valid n J2 φ2) :
    Jet174.Valid n (j174Add J1 J2) (fun u => φ1 u + φ2 u) where
  an := fun u => (h1.an u).add (h2.an u)
  cMem := iPlus_mem h1.cMem h2.cMem
  bMem := fun u hu => iPlus_mem (h1.bMem u hu) (h2.bMem u hu)
  gMem := fun u hu k => by
    have hd1 := (h1.an u).differentiableAt.hasFDerivAt
    have hd2 := (h2.an u).differentiableAt.hasFDerivAt
    have hda : HasFDerivAt (fun v => φ1 v + φ2 v) (fderiv ℝ φ1 u + fderiv ℝ φ2 u) u := hd1.add hd2
    rw [hda.fderiv]
    change (gradEntry (j174Add J1 J2).bGrad k.val).Mem
      (fderiv ℝ φ1 u (Pi.single k 1) + fderiv ℝ φ2 u (Pi.single k 1))
    exact gradEntry_g174Add J1.bGrad J2.bGrad k.val _ _ (h1.gMem u hu k) (h2.gMem u hu k)

lemma j174Neg_valid {n : ℕ} {J : Jet174} {φ : VecN n → ℝ}
    (h : Jet174.Valid n J φ) :
    Jet174.Valid n (j174Neg J) (fun u => -φ u) where
  an := fun u => (h.an u).neg
  cMem := iNeg_mem h.cMem
  bMem := fun u hu => iNeg_mem (h.bMem u hu)
  gMem := fun u hu k => by
    have hd := (h.an u).differentiableAt.hasFDerivAt
    have hdn : HasFDerivAt (fun v => -φ v) (-fderiv ℝ φ u) u := hd.neg
    rw [hdn.fderiv]
    change (gradEntry (j174Neg J).bGrad k.val).Mem (-(fderiv ℝ φ u (Pi.single k 1)))
    exact gradEntry_g174Neg J.bGrad k.val _ (h.gMem u hu k)

lemma j174Mul_valid {n : ℕ} {J1 J2 : Jet174} {φ1 φ2 : VecN n → ℝ}
    (h1 : Jet174.Valid n J1 φ1) (h2 : Jet174.Valid n J2 φ2) :
    Jet174.Valid n (j174Mul J1 J2) (fun u => φ1 u * φ2 u) where
  an := fun u => (h1.an u).mul (h2.an u)
  cMem := iMul_mem h1.cMem h2.cMem
  bMem := fun u hu => iMul_mem (h1.bMem u hu) (h2.bMem u hu)
  gMem := fun u hu k => by
    have hd1 := (h1.an u).differentiableAt.hasFDerivAt
    have hd2 := (h2.an u).differentiableAt.hasFDerivAt
    have hdm : HasFDerivAt (fun v => φ1 v * φ2 v)
        (φ1 u • fderiv ℝ φ2 u + φ2 u • fderiv ℝ φ1 u) u := hd1.mul hd2
    rw [hdm.fderiv]
    have happly : ((φ1 u • fderiv ℝ φ2 u + φ2 u • fderiv ℝ φ1 u) : VecN n →L[ℝ] ℝ) (Pi.single k 1) =
        φ2 u * (fderiv ℝ φ1 u (Pi.single k 1)) + φ1 u * (fderiv ℝ φ2 u (Pi.single k 1)) := by
      change φ1 u * (fderiv ℝ φ2 u (Pi.single k 1)) + φ2 u * (fderiv ℝ φ1 u (Pi.single k 1)) = _
      ring
    rw [happly]
    exact gradEntry_g174Add _ _ k.val _ _
      (gradEntry_g174Scale J2.bVal J1.bGrad k.val _ _ (h2.bMem u hu) (h1.gMem u hu k))
      (gradEntry_g174Scale J1.bVal J2.bGrad k.val _ _ (h1.bMem u hu) (h2.gMem u hu k))

/-! ### 4. Parameter Jet Initialization Soundness (`makeParamJets174`) -/

private lemma findActiveIdx_lt {active : List Nat} {pos start idx : Nat}
    (h : findActiveIdx active pos start = some idx) :
    idx < start + active.length := by
  induction active generalizing start with
  | nil => simp [findActiveIdx] at h
  | cons a as ih =>
    unfold findActiveIdx at h
    by_cases heq : (a == pos) = true
    · simp [heq] at h; subst h; simp
    · simp [heq] at h
      have h1 := ih h
      simp; omega

def realParamFn (n : ℕ) (active : List Nat) (w : Int) (pos : Nat) : VecN n → ℝ :=
  let v0 : ℝ := ((w * ((2 : Int) ^ 46) : Int) : ℝ) / S174R
  match findActiveIdx active pos 0 with
  | none => fun _ => v0
  | some idx =>
    if hlt : idx < n then fun u => v0 + u ⟨idx, hlt⟩ else fun _ => v0

def makeRealParams (n : ℕ) (weights : List Int) (active : List Nat) : List (VecN n → ℝ) :=
  let rec go : List Int → Nat → List (VecN n → ℝ)
    | [], _ => []
    | w :: ws, pos => realParamFn n active w pos :: go ws (pos + 1)
  go weights 0

lemma makeParamJets174_valid (weights : List Int) (active : List Nat) :
    List.Forall₂ (Jet174.Valid active.length)
      (makeParamJets174 weights active)
      (makeRealParams active.length weights active) := by
  let n := active.length
  suffices hgo : ∀ (ws : List Int) (pos : Nat),
      List.Forall₂ (Jet174.Valid n) (makeParamJets174.go active ((2 : Int) ^ 46) ws pos)
        (makeRealParams.go n active ws pos) from hgo weights 0
  intro ws
  induction ws with
  | nil => intro _; exact .nil
  | cons w rest ih =>
    intro pos
    refine .cons ?_ (ih (pos + 1))
    dsimp [makeParamJets174.go, makeRealParams.go, realParamFn]
    let c : Int := w * ((2 : Int) ^ 46)
    let v0 : ℝ := (c : ℝ) / S174R
    cases hf : findActiveIdx active pos 0 with
    | none =>
      refine ⟨fun _ => analyticAt_const, ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
      · simpa [c, v0] using iPoint_mem c
      · simpa [c, v0] using iPoint_mem c
      · simp [gradEntry, iZero_mem]
    | some idx =>
      have hlt : idx < n := by simpa [n] using findActiveIdx_lt hf
      simp only [hlt, ↓reduceDIte]
      let jFin : Fin n := ⟨idx, hlt⟩
      let L : VecN n →L[ℝ] ℝ := ContinuousLinearMap.proj jFin
      have han_u : ∀ u : VecN n, AnalyticAt ℝ (fun v : VecN n => v0 + v jFin) u :=
        fun u => analyticAt_const.add (L.analyticAt u)
      refine ⟨han_u, ?_, ?_, ?_⟩
      · simpa [c, v0, jFin] using iPoint_mem c
      · intro u hu
        have habs : |u jFin| ≤ δ72 := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm u jFin).trans hu
        rw [abs_le] at habs
        have h1 : -(RAD102 : ℝ) ≤ u jFin * S174R := by
          rw [RAD102_cast]
          have hmul := mul_le_mul_of_nonneg_right habs.1 S174R_pos.le
          have hdiv : -δ72 * S174R = -RAD102R := by
            unfold δ72
            rw [neg_mul, div_mul_cancel₀ _ S174R_ne_zero]
          linarith
        have h2 : u jFin * S174R ≤ (RAD102 : ℝ) := by
          rw [RAD102_cast]
          have hmul := mul_le_mul_of_nonneg_right habs.2 S174R_pos.le
          have hdiv : δ72 * S174R = RAD102R := by
            unfold δ72
            exact div_mul_cancel₀ _ S174R_ne_zero
          linarith
        have hv0 : v0 * S174R = (c : ℝ) := div_mul_cancel₀ _ S174R_ne_zero
        change (((c - RAD102 : Int) : ℝ) ≤ (v0 + u jFin) * S174R ∧
          (v0 + u jFin) * S174R ≤ ((c + RAD102 : Int) : ℝ))
        push_cast
        constructor <;> linarith
      · intro u _ k
        have hdf : HasFDerivAt (fun v : VecN n => v0 + v jFin) L u := by
          have h1 : HasFDerivAt (fun v : VecN n => v0 + v jFin) ((0 : VecN n →L[ℝ] ℝ) + L) u :=
            (hasFDerivAt_const v0 u).add (L.hasFDerivAt (x := u))
          rw [zero_add] at h1
          exact h1
        change (gradEntry (unitGrad174 idx) k.val).Mem
          ((fderiv ℝ (fun v : VecN n => v0 + v jFin) u) (Pi.single k 1))
        rw [hdf.fderiv, gradEntry_unitGrad174]
        dsimp [L]
        by_cases hkj : k.val = idx
        · have hk_eq : jFin = k := Fin.ext hkj.symm
          simp [hkj, hk_eq, Pi.single_eq_same, iOne_mem]
        · have hk_ne : jFin ≠ k := fun h => hkj (congrArg Fin.val h).symm
          simp [hkj, Pi.single_eq_of_ne hk_ne, iZero_mem]

/-! ### 5. Reduced-Register Polynomial Semantics & `BankWF` Invariant -/

abbrev PJet (n : ℕ) := List (VecN n → ℝ)

def evalList {n : ℕ} (P : PJet n) (u : VecN n) : List ℝ :=
  P.map (fun φ => φ u)

def evalPoly {n : ℕ} (P : PJet n) (u : VecN n) : ℝ[X] :=
  Degree30.readPoly (evalList P u)

lemma evalPoly_coeff {n : ℕ} (P : PJet n) (u : VecN n) (k : ℕ) :
    (evalPoly P u).coeff k = (P[k]?.getD (fun _ => 0)) u := by
  rw [evalPoly, Degree30.read_coeff, evalList, List.getElem?_map]
  cases P[k]? <;> rfl

lemma evalPoly_natDegree_le {n : ℕ} {P : PJet n} {d : ℕ} (hlen : P.length ≤ d + 1) (u : VecN n) :
    (evalPoly P u).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  rw [evalPoly_coeff, List.getElem?_eq_none (by omega)]
  rfl

def pRealAdd {n : ℕ} : PJet n → PJet n → PJet n
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (fun u => x u + y u) :: pRealAdd xs ys

def pRealScale {n : ℕ} (c : VecN n → ℝ) (p : PJet n) : PJet n :=
  p.map (fun x u => c u * x u)

def pRealMul {n : ℕ} : PJet n → PJet n → PJet n
  | [], _ => []
  | x :: xs, ys => pRealAdd (pRealScale x ys) ((fun _ => 0) :: pRealMul xs ys)

def extractAndZeroAtReal {n : ℕ} : PJet n → Nat → ((VecN n → ℝ) × PJet n)
  | [], _ => (fun _ => 0, [])
  | x :: xs, 0 => (x, (fun _ => 0) :: xs)
  | x :: xs, k + 1 =>
    match extractAndZeroAtReal xs k with
    | (pd, xs') => (pd, x :: xs')

def reducePivotsReal {n : ℕ} (p : PJet n) : List (Nat × PJet n) → PJet n
  | [] => p
  | (d, wd) :: rest =>
    match extractAndZeroAtReal p d with
    | (pd, pZeroed) =>
      let sc : VecN n → ℝ := fun u => -pd u
      let p' := pRealAdd pZeroed (pRealScale sc (wd.take d))
      reducePivotsReal p' rest

abbrev PValid (n : ℕ) (PJ : List Jet174) (PR : PJet n) : Prop :=
  List.Forall₂ (Jet174.Valid n) PJ PR

lemma p174Add_valid {n : ℕ} {A1 A2 : List Jet174} {B1 B2 : PJet n}
    (h1 : PValid n A1 B1) (h2 : PValid n A2 B2) :
    PValid n (p174Add A1 A2) (pRealAdd B1 B2) := by
  induction h1 generalizing A2 B2 with
  | nil => simpa [p174Add, pRealAdd] using h2
  | @cons x1 y1 xs1 ys1 hx hxs ih =>
    cases h2 with
    | nil =>
      simpa [p174Add, pRealAdd] using List.Forall₂.cons hx hxs
    | @cons x2 y2 xs2 ys2 hy hys =>
      exact List.Forall₂.cons (j174Add_valid hx hy) (ih hys)

lemma p174Scale_valid {n : ℕ} {cJ : Jet174} {cR : VecN n → ℝ}
    {PJ : List Jet174} {PR : PJet n}
    (hc : Jet174.Valid n cJ cR) (hp : PValid n PJ PR) :
    PValid n (p174Scale cJ PJ) (pRealScale cR PR) := by
  induction hp with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (j174Mul_valid hc hx) ih

lemma p174Mul_valid {n : ℕ} {A1 A2 : List Jet174} {B1 B2 : PJet n}
    (h1 : PValid n A1 B1) (h2 : PValid n A2 B2) :
    PValid n (p174Mul A1 A2) (pRealMul B1 B2) := by
  induction h1 with
  | nil => exact .nil
  | cons hx _ ih =>
    exact p174Add_valid (p174Scale_valid hx h2) (.cons (j174Zero_valid n) ih)

lemma pRealAdd_length {n : ℕ} (A B : PJet n) :
    (pRealAdd A B).length = max A.length B.length := by
  induction A generalizing B with
  | nil => simp [pRealAdd]
  | cons a as ih =>
    cases B with
    | nil => simp [pRealAdd]
    | cons b bs => simp [pRealAdd, ih bs, Nat.succ_max_succ]

lemma pRealScale_length {n : ℕ} (c : VecN n → ℝ) (A : PJet n) :
    (pRealScale c A).length = A.length := by
  simp [pRealScale]

lemma pRealMul_length {n : ℕ} (A B : PJet n) (ha : 1 ≤ A.length) (hb : 1 ≤ B.length) :
    (pRealMul A B).length = A.length + B.length - 1 := by
  induction A with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil =>
      change (pRealAdd (pRealScale x B) [fun _ => 0]).length = 1 + B.length - 1
      rw [pRealAdd_length, pRealScale_length, List.length_singleton]
      omega
    | cons x2 xs2 =>
      have hlen2 : 1 ≤ (x2 :: xs2).length := by simp
      have hrec := ih hlen2
      change (pRealAdd (pRealScale x B) ((fun _ => 0) :: pRealMul (x2 :: xs2) B)).length =
        (x :: x2 :: xs2).length + B.length - 1
      rw [pRealAdd_length, pRealScale_length, List.length_cons, hrec]
      simp only [List.length_cons]
      omega

lemma evalPoly_pRealAdd {n : ℕ} (A B : PJet n) (u : VecN n) :
    evalPoly (pRealAdd A B) u = evalPoly A u + evalPoly B u := by
  ext k
  rw [Polynomial.coeff_add, evalPoly_coeff, evalPoly_coeff, evalPoly_coeff]
  induction A generalizing B k with
  | nil => simp [pRealAdd]
  | cons a as ih =>
    cases B with
    | nil => simp [pRealAdd]
    | cons b bs =>
      cases k with
      | zero => simp [pRealAdd]
      | succ k => simpa [pRealAdd] using ih bs k

lemma evalPoly_pRealScale {n : ℕ} (c : VecN n → ℝ) (A : PJet n) (u : VecN n) :
    evalPoly (pRealScale c A) u = Polynomial.C (c u) * evalPoly A u := by
  ext k
  rw [Polynomial.coeff_C_mul, evalPoly_coeff, evalPoly_coeff, pRealScale, List.getElem?_map]
  cases A[k]? <;> simp

lemma evalPoly_cons {n : ℕ} (x : VecN n → ℝ) (xs : PJet n) (u : VecN n) :
    evalPoly (x :: xs) u = Polynomial.C (x u) + Polynomial.X * evalPoly xs u := by
  ext k
  cases k with
  | zero => simp [evalPoly_coeff]
  | succ k => simp [evalPoly_coeff, Polynomial.coeff_X_mul]

lemma evalPoly_pRealMul {n : ℕ} (A B : PJet n) (u : VecN n) :
    evalPoly (pRealMul A B) u = evalPoly A u * evalPoly B u := by
  induction A with
  | nil =>
    have h0 : evalPoly ([] : PJet n) u = 0 := by ext k; simp [evalPoly_coeff]
    simp [pRealMul, h0]
  | cons x xs ih =>
    rw [pRealMul, evalPoly_pRealAdd, evalPoly_pRealScale, evalPoly_cons, evalPoly_cons]
    simp only [map_zero, zero_add, ih]
    ring

lemma extractAndZeroAt174_valid {n : ℕ} {PJ : List Jet174} {PR : PJet n}
    (hp : PValid n PJ PR) (d : Nat) :
    Jet174.Valid n (extractAndZeroAt174 PJ d).1 (extractAndZeroAtReal PR d).1 ∧
      PValid n (extractAndZeroAt174 PJ d).2 (extractAndZeroAtReal PR d).2 := by
  induction hp generalizing d with
  | nil =>
    exact ⟨j174Zero_valid n, .nil⟩
  | @cons xJ xR xsJ xsR hx hxs ih =>
    cases d with
    | zero =>
      exact ⟨hx, List.Forall₂.cons (j174Zero_valid n) hxs⟩
    | succ d =>
      obtain ⟨hpd, hrest⟩ := ih d
      simpa [extractAndZeroAt174, extractAndZeroAtReal] using
        And.intro hpd (List.Forall₂.cons hx hrest)

lemma extractAndZeroAtReal_spec {n : ℕ} (P : PJet n) (d : Nat) (hd : d < P.length) :
    let res := extractAndZeroAtReal P d
    res.2.length = P.length ∧
    (∀ u, res.1 u = (evalPoly P u).coeff d) ∧
    (∀ u k, (evalPoly res.2 u).coeff k = if k = d then 0 else (evalPoly P u).coeff k) := by
  induction P generalizing d with
  | nil => simp at hd
  | cons x xs ih =>
    cases d with
    | zero =>
      refine ⟨by simp [extractAndZeroAtReal], fun u => by simp [extractAndZeroAtReal, evalPoly_coeff], ?_⟩
      intro u k
      cases k <;> simp [extractAndZeroAtReal, evalPoly_coeff]
    | succ d =>
      have hd' : d < xs.length := by simp at hd; omega
      obtain ⟨hlen, hpd, hcoeff⟩ := ih d hd'
      refine ⟨by simp [extractAndZeroAtReal, hlen], fun u => ?_, fun u k => ?_⟩
      · simpa [extractAndZeroAtReal, evalPoly_coeff] using hpd u
      · cases k with
        | zero => simp [extractAndZeroAtReal, evalPoly_coeff]
        | succ k =>
          simp only [extractAndZeroAtReal, evalPoly_coeff, List.getElem?_cons_succ] at hcoeff ⊢
          simpa [Nat.succ_inj] using hcoeff u k

lemma reducePivots174_valid {n : ℕ} {PJ : List Jet174} {PR : PJet n}
    (hp : PValid n PJ PR)
    {LJ : List (Nat × List Jet174)} {LR : List (Nat × PJet n)}
    (hL : List.Forall₂ (fun pj pr => pj.1 = pr.1 ∧ PValid n pj.2 pr.2) LJ LR) :
    PValid n (reducePivots174 PJ LJ) (reducePivotsReal PR LR) := by
  induction hL generalizing PJ PR with
  | nil => exact hp
  | @cons pj pr restJ restR hpj _ ih =>
    obtain ⟨dJ, wdJ⟩ := pj
    obtain ⟨dR, wdR⟩ := pr
    rcases hpj with ⟨rfl, hwd⟩
    obtain ⟨hpd, hpz⟩ := extractAndZeroAt174_valid hp dJ
    have htake : PValid n (wdJ.take dJ) (wdR.take dJ) := forall₂_take hwd dJ
    have hp' := p174Add_valid hpz (p174Scale_valid (j174Neg_valid hpd) htake)
    exact ih hp'

lemma evalPoly_take_monic {n : ℕ} {wd : PJet n} {d : Nat}
    (hlen : wd.length = d + 1) (hmon : ∀ u, (evalPoly wd u).coeff d = 1) (u : VecN n) :
    evalPoly (wd.take d) u = evalPoly wd u - Polynomial.X ^ d := by
  ext k
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, evalPoly_coeff, evalPoly_coeff]
  by_cases hkd : k < d
  · have hne : k ≠ d := by omega
    rw [List.getElem?_take_of_lt hkd]
    simp [hne]
  · have hnone : (wd.take d)[k]? = none := List.getElem?_eq_none (by simp; omega)
    rw [hnone]
    by_cases heq : k = d
    · subst heq
      have hm := hmon u
      rw [evalPoly_coeff] at hm
      simp [hm]
    · have hgt : wd.length ≤ k := by omega
      rw [List.getElem?_eq_none hgt]
      simp [heq]

structure BankWF (n : ℕ) (E : VecN n → Space ℝ)
    (WJ : List (Nat × List Jet174)) (WR : List (Nat × PJet n)) : Prop where
  rel : List.Forall₂ (fun pj pr => pj.1 = pr.1 ∧ PValid n pj.2 pr.2) WJ WR
  nonempty : WR ≠ []
  pos : ∀ p ∈ WR, 1 ≤ p.1
  pairwise_lt : WR.Pairwise (fun p q => p.1 < q.1)
  held : ∀ p ∈ WR, ∀ u, evalPoly p.2 u ∈ E u
  len_eq : ∀ p ∈ WR, p.2.length = p.1 + 1
  coeff_zero : ∀ p ∈ WR, ∀ u, (evalPoly p.2 u).coeff 0 = 0
  coeff_piv : ∀ p ∈ WR, ∀ q ∈ WR, ∀ u, (evalPoly p.2 u).coeff q.1 = if p.1 = q.1 then 1 else 0

lemma init_bankWF (n : ℕ) :
    BankWF n (fun _ => inputs ℝ)
      [(1, [j174Zero, j174One])]
      [(1, [(fun _ => 0), (fun _ => 1)])] := by
  have hev : ∀ u : VecN n, evalPoly [(fun _ => 0), (fun _ => 1)] u = Polynomial.X := by
    intro u; ext k
    rcases k with _ | _ | k
    · simp [evalPoly_coeff]
    · simp [evalPoly_coeff]
    · rw [evalPoly_coeff, Polynomial.coeff_X]
      simp
  refine
    { rel := .cons ⟨rfl, .cons (j174Zero_valid n) (.cons (j174One_valid n) .nil)⟩ .nil
      nonempty := by simp
      pos := by simp
      pairwise_lt := by simp
      held := by
        intro p hp u; simp at hp; subst hp; rw [hev u]
        exact Submodule.subset_span (by simp)
      len_eq := by simp
      coeff_zero := by intro p hp u; simp at hp; subst hp; simp [hev u]
      coeff_piv := by
        intro p hp q hq u; simp at hp hq; subst hp; subst hq; simp [hev u] }

lemma maxPivotDeg_eq {α β : Type} {L1 : List (Nat × α)} {L2 : List (Nat × β)}
    (h : List.Forall₂ (fun a b => a.1 = b.1) L1 L2) :
    maxPivotDeg L1 = maxPivotDeg L2 := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hab _ ih =>
    cases a; cases b; dsimp at hab; subst hab
    simp [maxPivotDeg, ih]

lemma le_maxPivotDeg {α : Type} {L : List (Nat × α)} {p : Nat × α} (hp : p ∈ L) :
    p.1 ≤ maxPivotDeg L := by
  induction L with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

lemma lookupBasis174_sound {n : ℕ} {WJ : List (Nat × List Jet174)} {WR : List (Nat × PJet n)}
    (hrel : List.Forall₂ (fun pj pr => pj.1 = pr.1 ∧ PValid n pj.2 pr.2) WJ WR)
    {target : Nat} {WaJ : List Jet174}
    (hlook : lookupBasis174 WJ target = some WaJ) :
    ∃ WaR : PJet n, (target, WaR) ∈ WR ∧ PValid n WaJ WaR := by
  induction hrel with
  | nil => simp [lookupBasis174] at hlook
  | @cons pj pr restJ restR hpj _ ih =>
    obtain ⟨dJ, pJ⟩ := pj
    obtain ⟨dR, pR⟩ := pr
    rcases hpj with ⟨rfl, hpv⟩
    unfold lookupBasis174 at hlook
    by_cases heq : (dJ == target) = true
    · simp [heq] at hlook
      have hd : dJ = target := of_decide_eq_true heq
      subst hd; subst hlook
      exact ⟨pR, List.Mem.head _, hpv⟩
    · simp [heq] at hlook
      obtain ⟨WaR, hmem, hv⟩ := ih hlook
      exact ⟨WaR, List.Mem.tail _ hmem, hv⟩

lemma buildLin174_sound {n : ℕ} {E : VecN n → Space ℝ}
    (head : Nat) (_hhead_pos : 1 ≤ head)
    {WJ : List (Nat × List Jet174)} {WR : List (Nat × PJet n)}
    (hrel : List.Forall₂ (fun pj pr => pj.1 = pr.1 ∧ PValid n pj.2 pr.2) WJ WR)
    (hheld : ∀ p ∈ WR, ∀ u, evalPoly p.2 u ∈ E u)
    (hlen : ∀ p ∈ WR, p.2.length = p.1 + 1)
    (hc0 : ∀ p ∈ WR, ∀ u, (evalPoly p.2 u).coeff 0 = 0)
    {accJ : List Jet174} {accR : PJet n}
    (hacc_v : PValid n accJ accR)
    (hacc_E : ∀ u, evalPoly accR u ∈ E u)
    (hacc_len : accR.length = head + 1)
    (hacc_c0 : ∀ u, (evalPoly accR u).coeff 0 = 0)
    (hacc_top : ∀ u, (evalPoly accR u).coeff head = 1)
    {remJ : List Jet174} {remR : PJet n}
    (hrem : PValid n remJ remR)
    {FJ rem1J : List Jet174}
    (hb : buildLin174 head WJ accJ remJ = some (FJ, rem1J)) :
    ∃ (FR rem1R : PJet n),
      PValid n FJ FR ∧
      PValid n rem1J rem1R ∧
      (∀ u, evalPoly FR u ∈ E u) ∧
      FR.length = head + 1 ∧
      (∀ u, (evalPoly FR u).coeff 0 = 0) ∧
      (∀ u, (evalPoly FR u).coeff head = 1) := by
  induction hrel generalizing accJ accR remJ remR with
  | nil =>
    simp [buildLin174] at hb
    rcases hb with ⟨rfl, rfl⟩
    exact ⟨accR, remR, hacc_v, hrem, hacc_E, hacc_len, hacc_c0, hacc_top⟩
  | @cons pj pr restJ restR hpj _ ih =>
    obtain ⟨dJ, h0J⟩ := pj
    obtain ⟨dR, h0R⟩ := pr
    rcases hpj with ⟨rfl, hh0v⟩
    unfold buildLin174 at hb
    by_cases hlt : dJ < head
    · simp only [hlt, ↓reduceIte] at hb
      cases hrem with
      | nil => simp at hb
      | @cons pJ pR psJ psR hpv hps =>
        simp only at hb
        let accR' := pRealAdd accR (pRealScale pR h0R)
        have hmem_cur : (dJ, h0R) ∈ (dJ, h0R) :: restR := List.Mem.head _
        have hh0_len : h0R.length = dJ + 1 := hlen _ hmem_cur
        have hacc_v' : PValid n (p174Add accJ (p174Scale pJ h0J)) accR' :=
          p174Add_valid hacc_v (p174Scale_valid hpv hh0v)
        have hacc_E' : ∀ u, evalPoly accR' u ∈ E u := by
          intro u
          rw [evalPoly_pRealAdd, evalPoly_pRealScale, ← Polynomial.smul_eq_C_mul]
          exact (E u).add_mem (hacc_E u) ((E u).smul_mem (pR u) (hheld _ hmem_cur u))
        have hacc_len' : accR'.length = head + 1 := by
          rw [pRealAdd_length, pRealScale_length, hacc_len, hh0_len]
          omega
        have hacc_c0' : ∀ u, (evalPoly accR' u).coeff 0 = 0 := by
          intro u
          rw [evalPoly_pRealAdd, evalPoly_pRealScale, Polynomial.coeff_add,
              Polynomial.coeff_C_mul, hacc_c0 u, hc0 _ hmem_cur u, mul_zero, add_zero]
        have hacc_top' : ∀ u, (evalPoly accR' u).coeff head = 1 := by
          intro u
          have hzero : (evalPoly h0R u).coeff head = 0 := by
            rw [evalPoly_coeff, List.getElem?_eq_none (by omega)]
            rfl
          rw [evalPoly_pRealAdd, evalPoly_pRealScale, Polynomial.coeff_add,
              Polynomial.coeff_C_mul, hacc_top u, hzero, mul_zero, add_zero]
        exact ih (fun p hp => hheld p (List.Mem.tail _ hp))
          (fun p hp => hlen p (List.Mem.tail _ hp))
          (fun p hp => hc0 p (List.Mem.tail _ hp))
          hacc_v' hacc_E' hacc_len' hacc_c0' hacc_top' hps hb
    · simp only [hlt, ↓reduceIte] at hb
      exact ih (fun p hp => hheld p (List.Mem.tail _ hp))
        (fun p hp => hlen p (List.Mem.tail _ hp))
        (fun p hp => hc0 p (List.Mem.tail _ hp))
        hacc_v hacc_E hacc_len hacc_c0 hacc_top hrem hb

lemma reducePivotsReal_spec {n : ℕ} {E : VecN n → Space ℝ} {r : Nat}
    (L : List (Nat × PJet n))
    (hdesc : L.Pairwise (fun p q => q.1 < p.1))
    (hpos : ∀ p ∈ L, 1 ≤ p.1)
    (hlt : ∀ p ∈ L, p.1 < r)
    (hheld : ∀ p ∈ L, ∀ u, evalPoly p.2 u ∈ E u)
    (hlen : ∀ p ∈ L, p.2.length = p.1 + 1)
    (hc0 : ∀ p ∈ L, ∀ u, (evalPoly p.2 u).coeff 0 = 0)
    (hmon : ∀ p ∈ L, ∀ u, (evalPoly p.2 u).coeff p.1 = 1)
    (cur : PJet n)
    (hcur_len : cur.length = r + 1)
    (hcur_E : ∀ u, evalPoly cur u ∈ E u)
    (hcur_c0 : ∀ u, (evalPoly cur u).coeff 0 = 0)
    (hcur_top : ∀ u, (evalPoly cur u).coeff r = 1) :
    let red := reducePivotsReal cur L
    red.length = r + 1 ∧
    (∀ u, evalPoly red u ∈ E u) ∧
    (∀ u, (evalPoly red u).coeff 0 = 0) ∧
    (∀ u, (evalPoly red u).coeff r = 1) ∧
    (∀ p ∈ L, ∀ u, (evalPoly red u).coeff p.1 = 0) ∧
    (∀ k, (∀ p ∈ L, p.1 < k) → ∀ u, (evalPoly red u).coeff k = (evalPoly cur u).coeff k) := by
  induction L generalizing cur with
  | nil =>
    exact ⟨hcur_len, hcur_E, hcur_c0, hcur_top, by simp, fun _ _ _ => rfl⟩
  | cons p rest ih =>
    obtain ⟨d, wd⟩ := p
    rw [List.pairwise_cons] at hdesc
    rcases hdesc with ⟨hgt_rest, hpair_rest⟩
    have hmem_p : (d, wd) ∈ (d, wd) :: rest := List.Mem.head _
    have hd_pos : 1 ≤ d := hpos _ hmem_p
    have hd_lt : d < r := hlt _ hmem_p
    have hwd_len : wd.length = d + 1 := hlen _ hmem_p
    have hd_cur : d < cur.length := by omega
    obtain ⟨hz_len, hpd_eq, hz_coeff⟩ := extractAndZeroAtReal_spec cur d hd_cur
    let pd := (extractAndZeroAtReal cur d).1
    let pZeroed := (extractAndZeroAtReal cur d).2
    let sc : VecN n → ℝ := fun u => -pd u
    let p' := pRealAdd pZeroed (pRealScale sc (wd.take d))
    have hp'_len : p'.length = r + 1 := by
      dsimp [p']
      rw [pRealAdd_length, pRealScale_length, hz_len, List.length_take, hwd_len, hcur_len]
      omega
    have hp'_poly : ∀ u, evalPoly p' u = evalPoly cur u - Polynomial.C (pd u) * evalPoly wd u := by
      intro u
      dsimp [p', sc]
      rw [evalPoly_pRealAdd, evalPoly_pRealScale,
          evalPoly_take_monic hwd_len (hmon _ hmem_p) u]
      ext k
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [hz_coeff u k]
      have hpd_u : pd u = (evalPoly cur u).coeff d := hpd_eq u
      rw [hpd_u]
      by_cases hkd : k = d
      · subst hkd; simp; ring
      · simp [hkd]; ring
    have hp'_E : ∀ u, evalPoly p' u ∈ E u := by
      intro u
      rw [hp'_poly u, ← Polynomial.smul_eq_C_mul]
      exact (E u).sub_mem (hcur_E u) ((E u).smul_mem (pd u) (hheld _ hmem_p u))
    have hp'_c0 : ∀ u, (evalPoly p' u).coeff 0 = 0 := by
      intro u
      rw [hp'_poly u, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          hcur_c0 u, hc0 _ hmem_p u, mul_zero, sub_zero]
    have hp'_gt : ∀ k, d < k → ∀ u, (evalPoly p' u).coeff k = (evalPoly cur u).coeff k := by
      intro k hk u
      have hwd_zero : (evalPoly wd u).coeff k = 0 := by
        rw [evalPoly_coeff, List.getElem?_eq_none (by omega)]
        rfl
      rw [hp'_poly u, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hwd_zero, mul_zero, sub_zero]
    have hp'_top : ∀ u, (evalPoly p' u).coeff r = 1 := by
      intro u; rw [hp'_gt r hd_lt u, hcur_top u]
    have hp'_d : ∀ u, (evalPoly p' u).coeff d = 0 := by
      intro u
      have hpd_u : pd u = (evalPoly cur u).coeff d := hpd_eq u
      rw [hp'_poly u, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          hpd_u, hmon _ hmem_p u, mul_one, sub_self]
    have hstep_def : reducePivotsReal cur ((d, wd) :: rest) = reducePivotsReal p' rest := rfl
    obtain ⟨hr_len, hr_E, hr_c0, hr_top, hr_piv, hr_above⟩ :=
      ih hpair_rest
        (fun q hq => hpos q (List.Mem.tail _ hq))
        (fun q hq => hlt q (List.Mem.tail _ hq))
        (fun q hq => hheld q (List.Mem.tail _ hq))
        (fun q hq => hlen q (List.Mem.tail _ hq))
        (fun q hq => hc0 q (List.Mem.tail _ hq))
        (fun q hq => hmon q (List.Mem.tail _ hq))
        p' hp'_len hp'_E hp'_c0 hp'_top
    rw [hstep_def]
    refine ⟨hr_len, hr_E, hr_c0, hr_top, ?_, ?_⟩
    · intro q hq u
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · dsimp only
        rw [hr_above d (fun q' hq' => hgt_rest q' hq') u, hp'_d u]
      · exact hr_piv q hq_rest u
    · intro k hk u
      have hdk : d < k := hk (d, wd) hmem_p
      rw [hr_above k (fun q' hq' => hk q' (List.Mem.tail _ hq')) u, hp'_gt k hdk u]

lemma coeff_mul_top {P Q : ℝ[X]} {a b : ℕ}
    (hPa : P.natDegree ≤ a) (hQb : Q.natDegree ≤ b) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro pq hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    by_cases h1 : a < pq.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPa h1), zero_mul]
    · have h2 : b < pq.2 := by
        have : pq.1 ≠ a := fun h => hne (Prod.ext h (by omega))
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQb h2), mul_zero]
  · intro habs; exfalso; exact habs (Finset.mem_antidiagonal.mpr rfl)

/-- Soundness of `runForward174`: produces a well-formed real register bank `WR` whose top register
`topR` has degree `r`, monic leading term `1`, vanishing constant and old-pivot terms, valid
`Jet174` enclosures, and every linear combination of `1` and registers in `WR` is computable in
`word.length` multiplications from `inputs ℝ`. -/
theorem runForward174_sound {n : ℕ} (word : List (Nat × Nat))
    {paramsJ : List Jet174} {paramsR : PJet n}
    (hparams : PValid n paramsJ paramsR)
    {WJ : List (Nat × List Jet174)} {topJ : List Jet174}
    (hrun : runForward174 word paramsJ = some (WJ, topJ)) :
    ∃ (E : VecN n → Space ℝ) (WR : List (Nat × PJet n)) (topR : PJet n),
      BankWF n E WJ WR ∧
      (∀ u : VecN n, (1 : ℝ[X]) ∈ E u) ∧
      (∀ u : VecN n, ∀ q ∈ E u, Computes (inputs ℝ) word.length q) ∧
      (∃ topDeg : Nat, WR.getLast? = some (topDeg, topR) ∧ WJ.getLast? = some (topDeg, topJ)) ∧
      PValid n topJ topR := by
  suffices hloop : ∀ (gs : List (Nat × Nat))
      (E : VecN n → Space ℝ)
      (curWJ : List (Nat × List Jet174)) (curWR : List (Nat × PJet n))
      (remJ : List Jet174) (remR : PJet n),
      BankWF n E curWJ curWR →
      (∀ u, (1 : ℝ[X]) ∈ E u) →
      PValid n remJ remR →
      runForward174.loop gs curWJ remJ = some (WJ, topJ) →
      ∃ (E_end : VecN n → Space ℝ) (WR : List (Nat × PJet n)) (topR : PJet n),
        BankWF n E_end WJ WR ∧
        (∀ u, (1 : ℝ[X]) ∈ E_end u) ∧
        (∀ u, ∀ q ∈ E_end u, Computes (E u) gs.length q) ∧
        (∃ topDeg : Nat, WR.getLast? = some (topDeg, topR) ∧ WJ.getLast? = some (topDeg, topJ)) ∧
        PValid n topJ topR by
    have hone : ∀ u : VecN n, (1 : ℝ[X]) ∈ inputs ℝ :=
      fun _ => Submodule.subset_span (by simp)
    exact hloop word (fun _ => inputs ℝ)
      [(1, [j174Zero, j174One])] [(1, [(fun _ => 0), (fun _ => 1)])]
      paramsJ paramsR (init_bankWF n) hone hparams hrun
  intro gs
  induction gs with
  | nil =>
    intro E curWJ curWR remJ remR hwf hone hrem hloop
    unfold runForward174.loop at hloop
    by_cases hempty : remJ.isEmpty = true
    · simp only [hempty, ↓reduceIte] at hloop
      cases hlastJ : curWJ.getLast? with
      | none => simp [hlastJ] at hloop
      | some pJ =>
        obtain ⟨topDeg, lastPJ⟩ := pJ
        simp only [hlastJ, Option.some.injEq, Prod.mk.injEq] at hloop
        rcases hloop with ⟨rfl, rfl⟩
        have hneR : curWR ≠ [] := hwf.nonempty
        cases hlastR : curWR.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hlastR) hneR
        | some pR =>
          obtain ⟨topDegR, topR⟩ := pR
          have hrel_last : topDeg = topDegR ∧ PValid n lastPJ topR := by
            have h1 := hwf.rel
            revert hlastJ hlastR
            clear * - h1
            induction h1 with
            | nil => simp
            | @cons a b as bs hab has ih =>
              cases has with
              | nil =>
                intro hJ hR
                simp at hJ hR
                subst hJ; subst hR
                exact hab
              | cons _ _ =>
                intro hJ hR
                rw [List.getLast?_cons_cons] at hJ hR
                exact ih hJ hR
          rcases hrel_last with ⟨rfl, htopV⟩
          refine ⟨E, curWR, topR, hwf, hone, fun u q hq => .finish hq,
            ⟨topDeg, hlastR, hlastJ⟩, htopV⟩
    · simp [hempty] at hloop
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    intro E curWJ curWR remJ remR hwf hone hrem hloop
    unfold runForward174.loop at hloop
    by_cases hle : a + b ≤ maxPivotDeg curWJ
    · simp [hle] at hloop
    · simp only [hle, ↓reduceIte] at hloop
      cases ha : lookupBasis174 curWJ a with
      | none => simp [ha] at hloop
      | some WaJ =>
        cases hb : lookupBasis174 curWJ b with
        | none => simp [ha, hb] at hloop
        | some WbJ =>
          simp only [ha, hb] at hloop
          cases hFJ : buildLin174 a curWJ WaJ remJ with
          | none => simp [hFJ] at hloop
          | some pF =>
            obtain ⟨FJ, rem1J⟩ := pF
            simp only [hFJ] at hloop
            cases hGJ : buildLin174 b curWJ WbJ rem1J with
            | none => simp [hGJ] at hloop
            | some pG =>
              obtain ⟨GJ, rem2J⟩ := pG
              simp only [hGJ] at hloop
              obtain ⟨WaR, hWa_mem, hWa_v⟩ := lookupBasis174_sound hwf.rel ha
              obtain ⟨WbR, hWb_mem, hWb_v⟩ := lookupBasis174_sound hwf.rel hb
              have ha_pos : 1 ≤ a := hwf.pos _ hWa_mem
              have hb_pos : 1 ≤ b := hwf.pos _ hWb_mem
              have hWa_top : ∀ u, (evalPoly WaR u).coeff a = 1 := by
                intro u; simpa using hwf.coeff_piv _ hWa_mem _ hWa_mem u
              have hWb_top : ∀ u, (evalPoly WbR u).coeff b = 1 := by
                intro u; simpa using hwf.coeff_piv _ hWb_mem _ hWb_mem u
              obtain ⟨FR, rem1R, hFR_v, hrem1_v, hFR_E, hFR_len, hFR_c0, hFR_top⟩ :=
                buildLin174_sound a ha_pos hwf.rel hwf.held hwf.len_eq hwf.coeff_zero
                  hWa_v (hwf.held _ hWa_mem) (hwf.len_eq _ hWa_mem)
                  (hwf.coeff_zero _ hWa_mem) hWa_top hrem hFJ
              obtain ⟨GR, rem2R, hGR_v, hrem2_v, hGR_E, hGR_len, hGR_c0, hGR_top⟩ :=
                buildLin174_sound b hb_pos hwf.rel hwf.held hwf.len_eq hwf.coeff_zero
                  hWb_v (hwf.held _ hWb_mem) (hwf.len_eq _ hWb_mem)
                  (hwf.coeff_zero _ hWb_mem) hWb_top hrem1_v hGJ
              let rawJ := p174Mul FJ GJ
              let rawR := pRealMul FR GR
              have hraw_v : PValid n rawJ rawR := p174Mul_valid hFR_v hGR_v
              let E' : VecN n → Space ℝ :=
                fun u => E u ⊔ Submodule.span ℝ {evalPoly FR u * evalPoly GR u}
              have hone' : ∀ u, (1 : ℝ[X]) ∈ E' u :=
                fun u => Submodule.mem_sup_left (hone u)
              have hheld_old' : ∀ p ∈ curWR, ∀ u, evalPoly p.2 u ∈ E' u :=
                fun p hp u => Submodule.mem_sup_left (hwf.held p hp u)
              have hraw_E' : ∀ u, evalPoly rawR u ∈ E' u := by
                intro u
                rw [evalPoly_pRealMul]
                exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
              have hraw_len : rawR.length = (a + b) + 1 := by
                rw [pRealMul_length FR GR (by omega) (by omega), hFR_len, hGR_len]
                omega
              have hraw_c0 : ∀ u, (evalPoly rawR u).coeff 0 = 0 := by
                intro u
                rw [evalPoly_pRealMul, Polynomial.mul_coeff_zero, hFR_c0 u, zero_mul]
              have hraw_top : ∀ u, (evalPoly rawR u).coeff (a + b) = 1 := by
                intro u
                rw [evalPoly_pRealMul,
                    coeff_mul_top (evalPoly_natDegree_le (by omega) u)
                      (evalPoly_natDegree_le (by omega) u),
                    hFR_top u, hGR_top u, mul_one]
              have hmax_eq : maxPivotDeg curWJ = maxPivotDeg curWR :=
                maxPivotDeg_eq (hwf.rel.imp (fun _ _ h => h.1))
              have hlt_ab : ∀ p ∈ curWR, p.1 < a + b := by
                intro p hp
                have h1 : p.1 ≤ maxPivotDeg curWR := le_maxPivotDeg hp
                omega
              have hrev_rel : List.Forall₂
                  (fun pj pr => pj.1 = pr.1 ∧ PValid n pj.2 pr.2) curWJ.reverse curWR.reverse :=
                forall₂_reverse hwf.rel
              let redJ := reducePivots174 rawJ curWJ.reverse
              let redR := reducePivotsReal rawR curWR.reverse
              have hred_v : PValid n redJ redR := reducePivots174_valid hraw_v hrev_rel
              have hdesc : curWR.reverse.Pairwise (fun p q => q.1 < p.1) :=
                List.pairwise_reverse.mpr hwf.pairwise_lt
              obtain ⟨hred_len, hred_E', hred_c0, hred_top, hred_piv, _⟩ :=
                reducePivotsReal_spec curWR.reverse hdesc
                  (fun p hp => hwf.pos p (List.mem_reverse.mp hp))
                  (fun p hp => hlt_ab p (List.mem_reverse.mp hp))
                  (fun p hp => hheld_old' p (List.mem_reverse.mp hp))
                  (fun p hp => hwf.len_eq p (List.mem_reverse.mp hp))
                  (fun p hp => hwf.coeff_zero p (List.mem_reverse.mp hp))
                  (fun p hp u => by
                    have hm := List.mem_reverse.mp hp
                    simpa using hwf.coeff_piv p hm p hm u)
                  rawR hraw_len hraw_E' hraw_c0 hraw_top
              have hwf' : BankWF n E' (curWJ ++ [(a + b, redJ)]) (curWR ++ [(a + b, redR)]) := by
                refine
                  { rel := forall₂_append hwf.rel (.cons ⟨rfl, hred_v⟩ .nil)
                    nonempty := by simp
                    pos := by
                      intro p hp
                      rcases List.mem_append.mp hp with h1 | h2
                      · exact hwf.pos p h1
                      · simp at h2; subst h2; dsimp; omega
                    pairwise_lt := by
                      rw [List.pairwise_append]
                      refine ⟨hwf.pairwise_lt, by simp, ?_⟩
                      intro p hp q hq
                      simp at hq; subst hq
                      exact hlt_ab p hp
                    held := by
                      intro p hp u
                      rcases List.mem_append.mp hp with h1 | h2
                      · exact hheld_old' p h1 u
                      · simp at h2; subst h2; exact hred_E' u
                    len_eq := by
                      intro p hp
                      rcases List.mem_append.mp hp with h1 | h2
                      · exact hwf.len_eq p h1
                      · simp at h2; subst h2; exact hred_len
                    coeff_zero := by
                      intro p hp u
                      rcases List.mem_append.mp hp with h1 | h2
                      · exact hwf.coeff_zero p h1 u
                      · simp at h2; subst h2; exact hred_c0 u
                    coeff_piv := by
                      intro p hp q hq u
                      rcases List.mem_append.mp hp with hp1 | hp2 <;>
                        rcases List.mem_append.mp hq with hq1 | hq2
                      · exact hwf.coeff_piv p hp1 q hq1 u
                      · simp at hq2; subst hq2
                        have hlt1 : p.1 < a + b := hlt_ab p hp1
                        have hne : p.1 ≠ a + b := ne_of_lt hlt1
                        simp only [hne, ↓reduceIte]
                        rw [evalPoly_coeff, List.getElem?_eq_none (by rw [hwf.len_eq p hp1]; omega)]
                        rfl
                      · simp at hp2; subst hp2
                        have hlt1 : q.1 < a + b := hlt_ab q hq1
                        have hne : a + b ≠ q.1 := ne_of_gt hlt1
                        simp only [hne, ↓reduceIte]
                        exact hred_piv q (List.mem_reverse.mpr hq1) u
                      · simp at hp2 hq2; subst hp2; subst hq2
                        simpa using hred_top u }
              obtain ⟨E_end, WR, topR, hwf_end, hone_end, hcomp_end, hlast_end, htopV_end⟩ :=
                ih E' (curWJ ++ [(a + b, redJ)]) (curWR ++ [(a + b, redR)]) rem2J rem2R
                  hwf' hone' hrem2_v hloop
              refine ⟨E_end, WR, topR, hwf_end, hone_end, ?_, hlast_end, htopV_end⟩
              intro u q hq
              rw [List.length_cons]
              exact Computes.gate (hFR_E u) (hGR_E u) (hcomp_end u q hq)

end

end Ch6Upper.Real67
