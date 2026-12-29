module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Bounds on the cost of copying a frame across the remaining axes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle.Lift

variable {a b c j l w u t r q k z : ℕ}
variable {P x : ℕ}

theorem long (hb : 96 ≤ b) (hp : P ≤ 4*b) (hu : P ≤ 2*b+3*x) (hx : 5 ≤ x) :
    P*(P+2*x) ≤ x*(b*b) := by
  rcases hx.eq_or_lt with ht|ht
  · subst x
    have hh := Nat.mul_le_mul hu (Nat.add_le_add_right hu (2*5))
    have hk := Nat.mul_le_mul_right (b-96) hb
    have he := Nat.sub_add_cancel hb
    nlinarith only [hh,hk,hb,he,congrArg (fun u => u*b) he]
  have h₁ : P*P ≤ 4*b*b+18*b*x := by
    have hz := Nat.mul_le_mul_left P hu
    have hy := Nat.mul_le_mul_right (2*b) hu
    nlinarith only [hz,hy,Nat.mul_le_mul_right (3*x) hp]
  have h₂ : 4*b+26*x ≤ x*b := by
    have h₀ := Nat.mul_le_mul_right (b-96) (show 6 ≤ x by omega)
    nlinarith only [h₀,Nat.sub_add_cancel hb,congrArg (fun z => x*z) (Nat.sub_add_cancel hb),
      hb,ht,Nat.zero_le (b-96)]
  nlinarith only [h₁,Nat.mul_le_mul_right (2*x) hp,Nat.mul_le_mul_right b h₂]

theorem easy_margin (he : easy a b c = true)
    (hv : u ≤ a) (hw : 0 < w) (hu : u ≤ w*(c-1)) :
    let P := a+b+c-2+u
    ∃ l, 0 < l ∧ l ≤ w ∧ P*(P+l*budget a b c) ≤ l*(a*b*c) := by
  intro P
  have H := Bool.and_eq_true_iff.mp he
  obtain ⟨_,h₁⟩ := Bool.and_eq_true_iff.mp H.1
  by_cases ht : w ≤ 5
  · have hx := Twin.Check.all h₁ (w-1) (by omega)
    rw [Nat.sub_add_cancel hw] at hx
    simp only [margin,decide_eq_true_eq] at hx
    have hm : P ≤ a+b+c-2+min a (w*(c-1)) := by unfold P; omega
    exact ⟨w,hw,le_rfl,(Nat.mul_le_mul hm (Nat.add_le_add_right hm _)).trans hx⟩
  have hx := H.2
  simp only [margin,decide_eq_true_eq] at hx
  have hm : P ≤ a+b+c-2+a := by unfold P; omega
  exact ⟨6,by decide,by omega,(Nat.mul_le_mul hm (Nat.add_le_add_right hm _)).trans hx⟩

theorem long_margin (ha : 96≤a) (hc : c≤47) (hl : a<b) (hb : b+2≤a+c)
    (hv : u ≤ a) (hw : 0 < w) (hu : u ≤ w*(c-1)) (hx : 5 ≤ w*c) :
    let P := a+b+c-2+u
    ∃ l, 0 < l ∧ l ≤ w ∧ P*(P+l*budget a b c) ≤ l*(a*b*c) := by
  intro P
  have h₁ : P ≤ 4*a := by unfold P;omega
  have h₂ : P ≤ 2*a+3*(w*c) := by
    have ht := Nat.mul_le_mul_right c hw
    have hv' := Nat.mul_le_mul_left w (show c-1 ≤ c by omega)
    change 1*c ≤ w*c at ht
    rw [one_mul] at ht
    unfold P
    omega
  have h₃ := long ha h₁ h₂ hx
  refine ⟨w,hw,le_rfl,?_⟩
  rw [budget,ite_eq_right (by omega : ¬a ≤ c+4),show w*(2*c)=2*(w*c) by ring]
  exact h₃.trans (by nlinarith only [Nat.mul_le_mul_left (w*c*a) hl.le])

end RankCompetition.TR05.Jet.Triangle.Lift
