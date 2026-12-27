import FirstPeakTenthQuarticExclude
import FirstPeakTenthFast
import FirstPoleWideControl
import FirstPeakTenthVerticalEnd
import FirstPeakAxesEnd

/-! A pole of the quartic is impossible for the original tenth unit with a small ninth and a small fifth remainder. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}

theorem scaled_linear (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (ht : 1<A.valuation w.t)
    (h0 : size A.valuation w.s w.r≤A.valuation w.t) :
    A.valuation (w.t⁻¹*w.s)≤1 ∧ A.valuation (w.t⁻¹*w.r)≤A.valuation o := by
  let v := A.valuation
  have t : w.t≠0 := v.pos_iff.mp (zero_lt_one.trans ht)
  have low {r : K} (hr : v r≤v w.t) : v (w.t⁻¹*r)≤1 := by
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_left hr zero_le).trans ?_
    rw [←map_mul,inv_mul_cancel₀ t,map_one]
  have s := low (max_le_iff.mp h0).1
  have r := low (max_le_iff.mp h0).2
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have hz : v w.t⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ht
  refine ⟨s,Quartic.control_linear (top h) (graded m h hc) two three
    (v_top h.center (section_center _ _)) (w_top h.center (section_center _ _))
    hz (inv_mul_cancel₀ t) s r ?_⟩
  have eq := h.main_value w.c
  dsimp only at eq
  rw [eq]
  exact h.projected 5 (by decide)

theorem bounded_quartic {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1) :
    A.valuation (inputAt (original K σ) ρ).t≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  by_contra! t
  let w := inputAt (original K σ) ρ
  let Y := targetAt (original K σ) ρ
  let v := A.valuation
  let z := w.t⁻¹
  have n := v.pos_iff.mp (zero_lt_one.trans t)
  have hz : v z<1 := by rw [show z=w.t⁻¹ from rfl,map_inv₀];exact inv_lt_one_of_one_lt₀ t
  obtain ⟨o,m⟩ := choose h hc b g
  have k := h.model hc
  obtain ⟨s,r⟩ := scaled_linear m k hc t (no_fast hc hs ho h a b g t)
  let y := Rescaled.snapshot A w o z
  let u := red A (Y.coeff 29/o)
  let p := red A (entry Y w/o)
  let Q := z^2*w.c
  have unit : y.a=1 := by change red A w.a=1;rw [show w.a=1 from a,red_one]
  have hd : Rescaled.signedHead u y p := independent_head m k hc a
  have sg : 15*y.d^2-3*y.d+4≠0 := (fixed hs ho a k.d).2
  have one : v 1≤1 := (map_one v).le
  have apply_test (j l : K) (dj : v j≤1) (dl : v l≤1) (eq : l=j*Q) :
      Rescaled.test u y p (red A j) (red A l) :=
    Rescaled.extract m k hc (inv_mul_cancel₀ n) hz s r dj dl eq
  rcases le_or_gt (v Q) 1 with hq|hq
  · have f := apply_test 1 Q one hq (one_mul _).symm
    rw [red_one] at f
    exact Rescaled.impossible f rfl rfl rfl rfl unit hd sg (Or.inl rfl)
  have small : v Q⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hq
  have f := apply_test Q⁻¹ 1 small.le one (inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans hq))).symm
  rw [red_one,(reads.of_lt small).2] at f
  exact Rescaled.impossible f rfl rfl rfl rfl unit hd sg (Or.inr ⟨rfl,rfl⟩)

#print axioms scaled_linear
#print axioms bounded_quartic
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! At every tenth unit with strictly smaller ninth coefficient, the original odd place gives the complete finite direction test, including ties with either even coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem original_test (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1) :
    let w := inputAt (original K σ) ρ
    A.valuation w.g<1 ∧ Compact A.valuation w ∧
      ∃ (u : peakK q) (y : RowInput (peakK q)), Witness u y ∧ y.a=1 ∧
        (u≠0 ∨ y.b≠0 ∨ y.g≠0) := by
  have g := (h.model hc).g.lt_of_ne (fun e => h.no_tenthG hc hs ho a b e)
  have t := bounded_quartic hc hs ho h a b g
  exact ⟨g,compact_unit hc hs ho h a b g t,reduced hc hs ho h a b g t⟩

#print axioms original_test
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
