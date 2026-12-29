module

public import RankCompetition.TR05.JetTwinVolume

/-!
Margin estimates from size 64 using the number, rather than the total height, of the other axes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

variable {u P x D w : ℕ}

theorem slack (hb : 64 ≤ b) (hp : P ≤ 4*b) (hu : P ≤ 2*b+2*x) (hx : 5 ≤ x) :
    P*(P+2*x) ≤ x*(b*b) := by
  rcases hx.eq_or_lt with ht|ht
  · subst x
    have hh := Nat.mul_le_mul hu (Nat.add_le_add_right hu (2*5))
    have hk := Nat.mul_le_mul_right (b-64) hb
    have he := Nat.sub_add_cancel hb
    nlinarith only [hh,hk,hb,he,congrArg (fun u => u*b) he]
  have h₁ : P*P ≤ 4*b*b+12*b*x := by
    have hz := Nat.mul_le_mul_left P hu
    have hy := Nat.mul_le_mul_right (2*b) hu
    nlinarith only [hz,hy,Nat.mul_le_mul_right (2*x) hp]
  have h₂ : 4*b+20*x ≤ x*b := by
    have h₀ := Nat.mul_le_mul_right (b-64) (show 6 ≤ x by omega)
    nlinarith only [h₀,Nat.sub_add_cancel hb,congrArg (fun z => x*z) (Nat.sub_add_cancel hb),
      hb,ht,Nat.zero_le (b-64)]
  nlinarith only [h₁,Nat.mul_le_mul_right (2*x) hp,Nat.mul_le_mul_right b h₂]

theorem wide_margin (ha : 2 ≤ a) (hz : a ≤ 23) (hb : 64 ≤ b)
    (hu : u ≤ b) (hw : 0<w) (hl : u ≤ w*a) (hx : 5 ≤ w*a) :
    let P := b+b+a-2+u
    P ≤ b*b*a ∧ P*(P+w*(2*a)) ≤ w*(b*b*a) := by
  intro P
  have hp : P ≤ 4*b := by unfold P;omega
  have ha' : a ≤ w*a := (one_mul a).ge.trans (Nat.mul_le_mul_right _ hw)
  constructor
  · nlinarith only [hp,Nat.mul_le_mul_right b hb,Nat.mul_le_mul_left (b*b) ha,Nat.zero_le b]
  rw [show w*(2*a)=2*(w*a) by ring, show w*(b*b*a)=w*a*(b*b) by ring]
  exact slack hb hp (by unfold P;omega) hx

theorem giant (ha : 2 ≤ a) (hz : a ≤ 23) (hb : 64 ≤ b)
    (hu : b ≤ u) (hD : u^2 ≤ 2*D+22*u) :
    (b+b+a-2+u)^2*b ≤ D*(b*b*a) := by
  have h₁ : b+b+a-2+u ≤ 4*u := by omega
  have h₂ : u^2 ≤ 4*D := by
    have hx : 44*u ≤ u^2 := by nlinarith [show 44 ≤ u by omega]
    omega
  have h₃ : (b+b+a-2+u)^2 ≤ D*(b*a) := by
    have hv := Nat.pow_le_pow_left h₁ 2
    have hw := Nat.mul_le_mul_left D (Nat.mul_le_mul hb ha)
    nlinarith only [hv,hw,h₂,Nat.zero_le D]
  nlinarith only [Nat.mul_le_mul_right b h₃]

end RankCompetition.TR05.Jet.Twin
