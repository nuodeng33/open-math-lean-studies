module

public import RankCompetition.TR05.JetDuoProduce

/-!
The gap condition alone guarantees both spatial width constraints.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

variable {a b c h r q s : ℕ}
theorem tripled (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h₀ : 4 ≤ q) (h₁ : q*(a+b+c-2) ≤ a*b) : 3*q ≤ b := by
  have hd : q*(a+2*b-2) ≤ a*b := (Nat.mul_le_mul_left _ (by omega)).trans h₁
  have hx : q ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
    exact (Nat.mul_le_mul_left _ (by omega : b ≤ a+2*b-2)).trans hd
  have he : q*(3*b-2) ≤ b*b := by
    have ht : q*(a+2*b-2)+q*(b-a)=q*(3*b-2) := by rw [← mul_add];congr 1;omega
    nlinarith only [ht,hd,Nat.mul_le_mul_right (b-a) (hx.trans hab),
      congrArg (fun v => b*v) (Nat.add_sub_of_le hab)]
  by_contra! h
  have hl := Nat.mul_le_mul_right (3*b-2) (show b+1 ≤ 3*q by omega)
  nlinarith only [he,hl,congrArg (fun v => (b+1)*v) (show 3*b-2+2=3*b by omega),
    le_trans h₀ (hx.trans hab)]

theorem automatic (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd : r*(a+b+c-2) ≤ a*b*c) (hm : 4*(a+b-2) ≤ (r/c-2)^2) :
    Large a b c r (r/c) := by
  let t := r/c
  have h₁ : t*c ≤ r := Nat.div_mul_le_self _ _
  have h₂ : r < (t+1)*c := by
    rw [Nat.succ_mul,mul_comm t c]
    have := Nat.mod_add_div r c
    have := Nat.mod_lt r (by omega : 0<c)
    unfold t
    omega
  have hx : t*(a+b+c-2) ≤ a*b := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < c)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ h₁).trans hd
  change 4*(a+b-2) ≤ (t-2)^2 at hm
  have h₀ : 4 ≤ t := by
    by_contra! hc
    have := Nat.pow_le_pow_left (by omega : t-2 ≤ 1) 2
    omega
  have hb := tripled ha hab hbc h₀ hx
  refine ⟨h₀,hab,?_,by omega,hm,by omega,hd,h₁,h₂⟩
  have ht : t ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
    exact (Nat.mul_le_mul_left _ (by omega : b ≤ a+b+c-2)).trans hx
  by_contra! h
  have h₃ := Nat.mul_le_mul (Nat.sub_le t 2) (Nat.sub_le_sub_right ht 2)
  have h₄ := Nat.mul_le_mul_left t (show a-2 + 2*b ≤ a+b+c-2 by omega)
  have h₅ := Nat.mul_le_mul_right b (show a ≤ 2*t+1 by omega)
  have h₆ : (t-2)^2 ≤ b := by nlinarith only [hx,h₃,h₄,h₅]
  omega

end RankCompetition.TR05.Jet.Duo
