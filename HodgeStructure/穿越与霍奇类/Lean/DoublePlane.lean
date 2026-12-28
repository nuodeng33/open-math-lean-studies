import RootPassage

/-! A concrete unit-coordinate presentation of a double plane and its
pullback of O(1). The sextic is X^5 Z + Y^6 + Z^6. A phase multiplies
X,Y,Z by a and U by a^3. An answer in O(1) has weight one.
Theorems about algebraic surfaces as such are not used in this module. -/
noncomputable section
open scoped unitInterval Classical
open RootPassage

namespace DoublePlane

abbrev Four := ℂ × ℂ × ℂ × ℂ

def normModel : Set Four := {p |
   ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2.1‖ ^ 2 = (1:ℝ) ∧
   p.2.2.2^2 = p.1^5 * p.2.2.1 + p.2.1^6 + p.2.2.1^6}

abbrev Base := ↥normModel
abbrev X (p : Base) : ℂ := p.val.1
abbrev Y (p : Base) : ℂ := p.val.2.1

def rotate (a : ℂ) (p : Four) : Four :=
  (a*p.1,a*p.2.1,a*p.2.2.1,a^3*p.2.2.2)

def P (p : Base) : ℂ := X p ^ 3 + 3/4 * Y p ^ 3

def price (s t : ℝ) (v : I) : ℝ := (1-(v:ℝ))*s + (v:ℝ)*t

def Respects (A : Base × I → Finset ℂ) : Prop :=
  ∀ (p q : Base) (a : ℂ), ‖a‖ = 1 → q.val = rotate a p.val →
    ∀ v : I, A (q,v) = (A (p,v)).image (fun z => a*z)

def Serves (s t : ℝ) (n : ℕ) : Prop :=
  ∃ A : Base × I → Finset ℂ, HausdorffContinuous A ∧ Respects A ∧
    (∀ p, (A p).Nonempty) ∧
    (∀ p, ∀ z ∈ A p, ‖z^3 - P p.1‖ ≤ price s t p.2) ∧
    (∀ p, (A (p,1)).card ≤ n)

def pole : Base := ⟨(1,0,0,0), by simp [normModel]⟩

theorem at_pole : P pole = 1 := by simp [P,X,Y,pole]

theorem cont_X : Continuous X := continuous_fst.comp continuous_subtypeVal
theorem cont_Y : Continuous Y :=
  continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)
theorem cont_P : Continuous P :=
  (cont_X.pow 3).add (continuous_const.mul (cont_Y.pow 3))

theorem rotates_P {p q : Base} {a : ℂ} (h : q.val = rotate a p.val) :
    P q = a^3 * P p := by
  simp only [P,X,Y,h,rotate,mul_pow]
  ring

theorem price_range {s t : ℝ} (hst : s ≤ t) (v : I) :
    s ≤ price s t v ∧ price s t v ≤ t := by
  unfold price
  constructor
  · nlinarith [mul_nonneg v.property.1 (sub_nonneg.mpr hst)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr v.property.2) (sub_nonneg.mpr hst)]

theorem price_zero (s t : ℝ) : price s t 0 = s := by simp [price]
theorem price_one (s t : ℝ) : price s t 1 = t := by simp [price]
end DoublePlane
