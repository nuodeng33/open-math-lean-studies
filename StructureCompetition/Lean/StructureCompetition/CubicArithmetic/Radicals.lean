module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# An executable, exact sign test for sums of radicals

The data are formal expressions in a list of nonnegative radicands.
Evaluation may identify different expressions. No independence of the
square classes, factoring, interval precision, or separation bound is
required. Every comparison descends to a shorter list.
-/
@[expose] public section

namespace StructureCompetition.CubicArithmetic

inductive Quad : List ℕ → Type
  | base (r : ℚ) : Quad []
  | pair {ds : List ℕ} (d : ℕ) (a b : Quad ds) : Quad (d::ds)

noncomputable def value : {ds : List ℕ} → Quad ds → ℝ
  | _, .base r => (r : ℝ)
  | _, .pair d a b => value a + value b * Real.sqrt (d:ℝ)

def embed (r : ℚ) : (ds : List ℕ) → Quad ds
  | [] => .base r
  | d::ds => .pair d (embed r ds) (embed 0 ds)

def scale (r : ℚ) : {ds : List ℕ} → Quad ds → Quad ds
  | _, .base a => .base (r*a)
  | _, .pair d a b => .pair d (scale r a) (scale r b)

def plus : {ds : List ℕ} → Quad ds → Quad ds → Quad ds
  | [], .base a, .base b => .base (a+b)
  | d::_, .pair _ a b, .pair _ c e => .pair d (plus a c) (plus b e)

def times : {ds : List ℕ} → Quad ds → Quad ds → Quad ds
  | [], .base a, .base b => .base (a*b)
  | d::_, .pair _ a b, .pair _ c e =>
      .pair d (plus (times a c) (scale d (times b e))) (plus (times a e) (times b c))

variable {ds : List ℕ}

@[simp] theorem value_embed (r : ℚ) (ds : List ℕ) : value (embed r ds) = r := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih => simp [embed,value,ih]

@[simp] theorem value_scale (r : ℚ) (a : Quad ds) : value (scale r a) = (r:ℝ) * value a := by
  induction a with
  | base a => simp [scale,value]
  | pair d a b ha hb =>
    simp only [value,scale,ha,hb]
    ring

@[simp] theorem value_plus (a c : Quad ds) : value (plus a c) = value a + value c := by
  induction a with
  | base x => cases c; simp [plus,value]
  | pair d a b ha hb =>
    cases c
    simp only [plus,value,ha,hb]
    ring

@[simp] theorem value_times (a c : Quad ds) : value (times a c) = value a * value c := by
  induction a with
  | base x => cases c; simp [times,value]
  | pair d a b ha hb =>
    cases c with
    | pair _ x y =>
      simp only [times,value,value_plus,value_scale,ha,hb,Rat.cast_natCast]
      have h : Real.sqrt (d:ℝ)^2 = d := Real.sq_sqrt (by positivity)
      linear_combination -value b * value y * h

/-- Only in the opposite-sign cases is squaring used. -/
def nonnegative : {ds : List ℕ} → Quad ds → Bool
  | [], .base r => decide (0 ≤ r)
  | d::_, .pair _ a b =>
      if nonnegative a then
        if nonnegative b then true
        else nonnegative (plus (times a a) (scale (-(d:ℚ)) (times b b)))
      else
        if nonnegative b then nonnegative (plus (scale d (times b b)) (scale (-1) (times a a)))
        else false
termination_by structural ds _ => ds

lemma nonnegative_pair_iff (d : ℕ) (a b : ℝ) :
    0 ≤ a + b * Real.sqrt (d:ℝ) ↔
    if 0 ≤ a then (if 0 ≤ b then True else 0 ≤ a*a - d*(b*b))
    else (if 0 ≤ b then 0 ≤ d*(b*b) - a*a else False) := by
  have hd := Real.sqrt_nonneg (d:ℝ)
  have he : (b * Real.sqrt (d:ℝ))^2 = (d:ℝ) * (b*b) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  split_ifs with ha hb hb
  · exact iff_of_true (add_nonneg ha (mul_nonneg hb hd)) trivial
  · have h₁ : 0 ≤ -(b * Real.sqrt (d:ℝ)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hd)
    rw [← he,← sq,sub_nonneg,← neg_sq (b * _),sq_le_sq₀ h₁ ha]
    constructor <;> intro h <;> linarith
  · have h₁ : 0 ≤ -a := neg_nonneg.mpr (le_of_not_ge ha)
    rw [← he,← sq,sub_nonneg,← neg_sq a,sq_le_sq₀ h₁ (mul_nonneg hb hd)]
    constructor <;> intro h <;> linarith
  · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hd
    exact iff_of_false (by linarith) id

theorem nonnegative_iff (a : Quad ds) : nonnegative a = true ↔ 0 ≤ value a := by
  induction ds with
  | nil => cases a; simp [value,nonnegative]
  | cons d ds ih =>
    cases a with
    | pair _ a b =>
      rw [nonnegative,value,nonnegative_pair_iff]
      by_cases ha : 0 ≤ value a <;> by_cases hb : 0 ≤ value b <;>
        simp [ih,ha,hb]

/-- A single rational affine function of a square root. -/
structure Term where
  constant : ℚ
  coeff : ℚ
  rad : ℕ
  deriving Repr

def opposite (x : Term) : Term := ⟨-x.constant,-x.coeff,x.rad⟩

noncomputable def readTerm (x : Term) : ℝ :=
  x.constant + (x.coeff:ℝ) * Real.sqrt (x.rad:ℝ)

@[simp] lemma read_opposite (x : Term) : readTerm (opposite x) = -readTerm x := by
  simp only [readTerm,opposite,Rat.cast_neg]
  ring

def pack : (xs : List Term) → Quad (xs.map Term.rad)
  | [] => .base 0
  | x::xs => .pair x.rad (plus (embed x.constant _) (pack xs)) (embed x.coeff _)

theorem read_pack (xs : List Term) : value (pack xs) = (xs.map readTerm).sum := by
  induction xs with
  | nil => simp [pack,value]
  | cons x xs ih =>
    rw [pack,value,value_plus,ih,value_embed,value_embed,List.map_cons,List.sum_cons]
    unfold readTerm
    ring

def testSum (xs : List Term) : Bool := nonnegative (pack xs)

theorem testSum_correct (xs : List Term) :
    testSum xs = true ↔ 0 ≤ (xs.map readTerm).sum := by
  rw [testSum,nonnegative_iff,read_pack]

/-- Dependent radical classes may cancel exactly. -/
theorem cancellation_test :
    testSum [⟨0,1,8⟩,⟨0,-2,2⟩] = true ∧
    testSum [⟨0,-1,8⟩,⟨0,2,2⟩] = true ∧
    testSum [⟨-1,1,8⟩,⟨0,-2,2⟩] = false := by
  have he : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 4 * 2 by norm_num,Real.sqrt_mul (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_,?_,Bool.eq_false_iff.mpr ?_⟩
  · rw [testSum_correct]
    norm_num [readTerm,he]
  · rw [testSum_correct]
    norm_num [readTerm,he]
  · rw [ne_eq,testSum_correct]
    norm_num [readTerm,he]

end StructureCompetition.CubicArithmetic
