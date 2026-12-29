module

public import RankCompetition.TR05.JetDuoShiftFloor

/-!
A pair of arbitrarily long axes, even with a fixed third dimension.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

variable {a b c h r q s : ℕ}
/-- Here c is the short axis. The long ones a ≤ b may grow without bound. -/
theorem balanced_floor (hc : 3 ≤ c) (hca : 8*c ≤ a) (hab : a ≤ b)
    (hn : b+18 ≤ a+c) (hb : 160 ≤ a)
    (hlo : q*(a+b+c-2) ≤ a*b) (hhi : a*b < (q+1)*(a+b+c-2)) :
    10 ≤ q ∧ 2*q+7 ≤ a ∧ a+b-2 < 5*(q-6) := by
  have h₁ : 8*a < 17*(q+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    have hu := Nat.mul_le_mul_left (q+1) (show 8*(a+b+c-2) ≤ 17*b by omega)
    nlinarith only [hu,hhi]
  have h₂ : 2*q+7 ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < a+b+c-2)
    have hv := Nat.mul_le_mul_left a (show 2*b+16 ≤ a+b+c-2 by omega)
    nlinarith only [hv,hlo,show 7*(a+b+c-2) ≤ 16*a by omega]
  omega

theorem balanced (hc : 3 ≤ c) (hca : 8*c ≤ a) (hab : a ≤ b)
    (hn : b+18 ≤ a+c) (hb : 160 ≤ a) :
    let t := a*b*c/(a+b+c-2)
    Narrow a b c t (t/c) 4 := by
  intro t
  have hr : t*(a+b+c-2) ≤ a*b*c := Nat.div_mul_le_self _ _
  have ht := Nat.div_mul_le_self t c
  have he : t < (t/c+1)*c := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add (by omega : 0 < c)
  have hx : t/c = a*b/(a+b+c-2) := by
    unfold t
    rw [Nat.div_div_eq_div_mul,Nat.mul_div_mul_right _ _ (by omega : 0<c)]
  have lo : t/c*(a+b+c-2) ≤ a*b := by rw [hx];exact Nat.div_mul_le_self _ _
  have hi : a*b < (t/c+1)*(a+b+c-2) := by
    rw [hx,Nat.succ_mul]
    exact Nat.lt_div_mul_add (by omega : 0 < a+b+c-2)
  obtain ⟨h₀,hu,hv⟩ := balanced_floor hc hca hab hn hb lo hi
  exact ⟨by omega,hab,by omega,by omega,by omega,hc,hr,ht,he⟩

end RankCompetition.TR05.Jet.Duo
