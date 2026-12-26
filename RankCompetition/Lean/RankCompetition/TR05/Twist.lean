import RankCompetition.TR05.Model
import NLA.TR06.SegreCoordinates
import Mathlib.MeasureTheory.Function.Jacobian

/-! Two ordinary pivot rows are repurposed as a tangent displacement
and its base point. This change of parameters is invertible off t = 0.
Its inverse transports the actual exceptional null set. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair

abbrev anchors (p : Entry n) (r : ℕ) (_ : Fin r) := p

abbrev Key (p : Entry n) (r : ℕ) := Coordinate (anchors p r)
abbrev Space (p : Entry n) (r : ℕ) := Parameter ℝ (anchors p r)

def time (p : Entry n) (a : Fin r) : Key p r := ⟨a,none⟩

variable {p : Entry n} {a b : Fin r}

def twist (a b : Fin r) (x : Space p r) : Space p r :=
  WithLp.toLp 2 fun z =>
    match z.2 with
    | none => if z.1 = a then (x (time p a))⁻¹ else
      if z.1 = b then x z - (x (time p a))⁻¹ else x z
    | some q => if z.1 = a then x ⟨b,some q⟩ + x (time p a) * x z else x z

def back (a b : Fin r) (x : Space p r) : Space p r :=
  WithLp.toLp 2 fun z =>
    match z.2 with
    | none => if z.1 = a then (x (time p a))⁻¹ else
      if z.1 = b then x z + x (time p a) else x z
    | some q => if z.1 = a then x (time p a) * (x z - x ⟨b,some q⟩) else x z

@[simp] theorem time_twist (a b : Fin r) (x : Space p r) :
    twist a b x (time p a) = (x (time p a))⁻¹ := by simp [twist,time]

theorem back_twist (hab : a ≠ b) {x : Space p r} (ht : x (time p a) ≠ 0) :
    back a b (twist a b x) = x := by
  ext ⟨l,c⟩
  cases c with
  | none =>
    by_cases h : l=a
    · subst l;simp [back,twist,time]
    by_cases k : l=b <;> simp [back,twist,time,h,k,Ne.symm hab]
  | some q =>
    by_cases h : l=a
    · subst l
      simp [back,twist,time,Ne.symm hab]
      exact inv_mul_cancel_left₀ ht _
    · simp [back,twist,h]

theorem dtwist {x : Space p r} (ht : x (time p a) ≠ 0) :
    DifferentiableAt ℝ (twist (p:=p) a b) x := by
  apply (differentiableAt_piLp 2).mpr
  have hinv := (PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 x (time p a)).differentiableAt.inv ht
  rintro ⟨l,c⟩
  cases c <;> simp only [twist, WithLp.ofLp_toLp] <;>
    split_ifs <;> first | exact hinv | fun_prop (disch:=assumption)

theorem dback {x : Space p r} (ht : x (time p a) ≠ 0) :
    DifferentiableAt ℝ (back (p:=p) a b) x := by
  apply (differentiableAt_piLp 2).mpr
  have hinv := (PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 x (time p a)).differentiableAt.inv ht
  rintro ⟨l,c⟩
  cases c <;> simp only [back, WithLp.ofLp_toLp] <;>
    split_ifs <;> first | exact hinv | fun_prop (disch:=assumption)

theorem ae_twist (hab : a ≠ b) {P : Space p r → Prop} (hp : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, x (time p a) ≠ 0 → P (twist a b x) := by
  let B := {x : Space p r | ¬P x ∧ x (time p a) ≠ 0}
  have hB : volume B = 0 := measure_mono_null (fun _ h => h.1) (ae_iff.mp hp)
  have hd : DifferentiableOn ℝ (back a b) B :=
    fun _ h => (dback h.2).differentiableWithinAt
  apply ae_iff.mpr
  apply measure_mono_null _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hB)
  intro x h
  obtain ⟨hx,hn⟩ := not_imp.mp h
  exact ⟨twist a b x,⟨hn,by rw [time_twist];exact inv_ne_zero hx⟩,back_twist hab hx⟩

end Pair
end RankCompetition.TR05
