module

public import RankCompetition.TR05.JetEdgeFloor

/-!
Half-product rounding with one small additional factor or two binary factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

variable {a b c j l w u t r q k z : ℕ}
theorem small_fourth (ha : 3 ≤ a) (ha' : a ≤ 4) (hb : 96 ≤ b)
    (hc : a+b-1 ≤ c) (hl : c < a+b-2+(j-1)) (hj : 2 ≤ j) (hj' : j ≤ a)
    (hr : r*(a+b+c-2+(j-1)) ≤ j*(a*b*c)) :
    ∃ t, 2 ≤ t ∧ t ≤ a*b/2 ∧ r ≤ j*t ∧ t*((j-1)+(a+b+c-3))+a ≤ a*b*c := by
  suffices ∃ t, 2 ≤ t ∧ t ≤ a*b/2 ∧ j*(a*b*c) < (j*t+1)*(a+b+c-2+(j-1)) ∧
      t*((j-1)+(a+b+c-3))+a ≤ a*b*c by
    obtain ⟨t,h₀,h₁,h₂,h₃⟩ := this
    exact ⟨t,h₀,h₁,Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (hr.trans_lt h₂)),h₃⟩
  have hw : a+b+c-2 = b+c+(a-2) ∧ a+b+c-3 = b+c+(a-3) := by omega
  rw [hw.1,hw.2]
  rcases (show a=3 ∧ j=3 ∧ c=b+2 ∨ a=4 ∧ j=3 ∧ c=b+3 ∨
    a=4 ∧ j=4 ∧ c=b+3 ∨ a=4 ∧ j=4 ∧ c=b+4 by omega) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · let t := (3*b-1)/2
    have h : 3*b ≤ 2*t+2 ∧ 2*t+1≤3*b := by unfold t;omega
    exact ⟨t,by omega,by omega,by nlinarith [Nat.mul_le_mul_right b h.1],by
      rw [show (3:ℕ)-1=2 by decide,show (3:ℕ)-3=0 by decide]
      nlinarith only [h.2,Nat.mul_le_mul_right b h.2,hb]⟩
  · exact ⟨2*b-1,by omega,by omega,by nlinarith [show 2*b-1+1=2*b by omega],
       by nlinarith [show 2*b-1+1=2*b by omega]⟩
  · exact ⟨2*b-2,by omega,by omega,by nlinarith [show 2*b-2+2=2*b by omega],
       by nlinarith [show 2*b-2+2=2*b by omega]⟩
  exact ⟨2*b-1,by omega,by omega,by nlinarith [show 2*b-1+1=2*b by omega],
       by nlinarith [show 2*b-1+1=2*b by omega]⟩

theorem small_double (hb : 4 ≤ b) (hr : r*(2+b+(b+1)-2+2) ≤ 4*(2*b*(b+1))) :
    r ≤ 2*(2*b-1) ∧ b*(1+(2+b+(b+1)-3))+2 ≤ 2*b*(b+1) ∧
    (2*b-1)*(1+(1+(2+b+(b+1)-3)))+2*2 ≤ 2*(2*b*(b+1)) := by
  have hw : 2*b-1+1=2*b := by omega
  rw [show 2+b+(b+1)-2+2=2*b+3 by omega] at hr
  rw [show 2+b+(b+1)-3=2*b by omega]
  refine ⟨?_,by nlinarith,by nlinarith⟩
  by_contra! hx
  nlinarith [show 4*b-1≤r by omega,show 4*b-1+1=4*b by omega]

end RankCompetition.TR05.Jet.Edge
