module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
The four-axis estimate for third largest dimension three or four, allowing different top dimensions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle.Lift

variable {a b c j l w u t r q k z : ℕ}
variable {x P : ℕ}

/-- Round the short-axis multiple to quarters, retaining the exact
remainder at the two half-integer boundaries. -/
theorem round (ha : 96 ≤ a) (hc : 3 ≤ c) (hc' : c ≤ 4)
    (hj : 2 ≤ j) (hj' : j ≤ c) (hx : x ≤ 4) :
    ∃ t, 4*t+c*x ≤ 2*c*a+2 ∧ 2*c*a ≤ 4*t+c*x+1 ∧
      j*(2*c*a) ≤ j*(4*t+c*x)+(if c=4 then 0 else 3) ∧ 2 ≤ t := by
  let t := (2*c*a+2-c*x)/4
  have hs := Nat.mul_le_mul hc' hx
  have hl : 6*a ≤ 2*c*a := Nat.mul_le_mul_right _ (by omega)
  have ht : 4*t+c*x ≤ 2*c*a+2 ∧ 2*c*a ≤ 4*t+c*x+1 ∧ 2 ≤ t := by unfold t;omega
  refine ⟨t,ht.1,ht.2.1,?_,ht.2.2⟩
  by_cases h : c=4
  · subst c
    rw [ite_eq_left rfl,add_zero]
    apply Nat.mul_le_mul_left
    unfold t;omega
  rw [ite_eq_right h]
  exact (Nat.mul_le_mul_left _ ht.2.1).trans (by rw [Nat.mul_succ];omega)

theorem fourth (ha : 96 ≤ a) (hc : 3 ≤ c) (hc' : c ≤ 4)
    (hl : a<b) (hb : b+2 ≤ a+c) (hj : 2 ≤ j) (hj' : j ≤ c)
    (hr : r*(a+b+c-2+(j-1)) ≤ j*(a*b*c)) :
    ∃ t, 2 ≤ t ∧ r ≤ j*t ∧ t ≤ Triangle.top a b c ∧
      t*((j-1)+(a+b+c-3))+2*c ≤ a*b*c := by
  let x := a+c+j-3-b
  let P := a+b+c-2+(j-1)
  have he : x ≤ 4 ∧ x+2*b=P ∧ P + 3 = a+b+c+j := by unfold x P;omega
  have hw : 2*a ≤ P ∧ P ≤ 2*a+7 := by omega
  have hx : x+2*(b-a) ≤ 7 := by omega
  obtain ⟨t,hu,hl',hv,ht⟩ := round ha hc hc' hj hj' he.1
  have id : (2*c*a)*P + c*x*(x+2*(b-a)) = c*x*P + 4*(a*b*c) := by
    have hn : P=2*b+x := by omega
    rw [hn]
    nlinarith only [congrArg (fun u => u*(2*c*x)) (Nat.sub_add_cancel hl.le)]
  have hm : r ≤ j*t := by
    by_contra! hyp
    have H := Nat.mul_le_mul_right P (show j*t+1 ≤ r by omega)
    have H' := congrArg (fun z => j*z) id
    have ht' := Nat.mul_le_mul_right P hv
    change r*P ≤ _ at hr
    split at ht'
    · have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (hj'.trans hc') hc') (Nat.mul_le_mul he.1 hx)
      nlinarith only [hr,H,H',ht',h₁,hw.1,ha]
    next h =>
      have h₀ : c ≤ 3 := by omega
      have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (hj'.trans h₀) h₀)
        (Nat.mul_le_mul (show x≤2 by unfold x;omega) (show x+2*(b-a)≤4 by unfold x;omega))
      nlinarith only [hr,H,H',ht',h₁,hw.1,ha]
  have hs := Nat.mul_le_mul hc' he.1
  have hy : 6*a ≤ 2*c*a := Nat.mul_le_mul_right _ (by omega)
  have hw₁ : t*P+2*c ≤ a*b*c+t := by
    nlinarith only [Nat.mul_le_mul_right P hu,id,hy,hs,ha,hw.2,hl',hc',
      Nat.zero_le (c*x*(x+2*(b-a)))]
  have hd : j-1+(a+b+c-3)+1=P := by omega
  rw [←hd,Nat.mul_succ] at hw₁
  have hf : t*(j-1+(a+b+c-3))+2*c ≤ a*b*c := by omega
  refine ⟨t,ht,hm,(Nat.le_div_iff_mul_le (by omega : 0<a+b+c-2)).mpr ?_,hf⟩
  exact (Nat.mul_le_mul_left t (show a+b+c-2≤j-1+(a+b+c-3) by omega)).trans (by omega)

end RankCompetition.TR05.Jet.Triangle.Lift
