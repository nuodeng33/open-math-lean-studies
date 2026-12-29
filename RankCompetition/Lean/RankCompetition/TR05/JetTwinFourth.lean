module

public import RankCompetition.TR05.JetCircuitRoutes
public import Mathlib.Tactic.Linarith

/-!
A single fourth axis in the narrow cases with three or four rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

variable {x : ℕ}

/-- Round the number of rows up only if at least a half is used. -/
theorem nearest (ha : 3 ≤ a) (h₄ : a ≤ 4) (hn : 2 ≤ n) (hna : n ≤ a)
    (hb : 64 ≤ b) (he : x+3=a+n) :
    ∃ t, 4*t+a*x ≤ 2*a*b+2 ∧ n*(2*a*b) ≤ n*(4*t+a*x)+(if a=4 then 0 else 3) ∧ 2 ≤ t := by
  let t := (2*a*b+2-a*x)/4
  have h₁ : a*x ≤ 20 := Nat.mul_le_mul h₄ (by omega : x ≤ 5)
  have h₂ : 2*3*64 ≤ 2*a*b := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
  have h₃ : 4*t+a*x ≤ 2*a*b+2 ∧ 2*a*b ≤ 4*t+a*x+1 ∧ 2 ≤ t := by unfold t;omega
  refine ⟨t,h₃.1,?_,h₃.2.2⟩
  by_cases hu : a=4
  · subst a
    rw [ite_eq_left rfl,add_zero]
    apply Nat.mul_le_mul_left
    unfold t;omega
  rw [ite_eq_right hu]
  exact (Nat.mul_le_mul_left _ h₃.2.1).trans (by rw [Nat.mul_succ];omega)

theorem fourth (ha : 3 ≤ a) (h₄ : a ≤ 4) (hn : 2 ≤ n) (hna : n ≤ a)
    (hb : 64 ≤ b) (he : x+3=a+n)
    (hr : r*(2*b+x) ≤ n*(b*b*a)) :
    ∃ t, 2 ≤ t ∧ r ≤ n*t ∧ t ≤ b*b*a/(b+b+a-2) ∧ t*((n-1)+(b+b+a-3))+a ≤ b*b*a := by
  obtain ⟨t,hu,hv,ht⟩ := nearest ha h₄ hn hna hb he
  have hx : x ≤ 5 := by omega
  have hi := Nat.mul_le_mul (Nat.mul_le_mul (hna.trans h₄) h₄) (Nat.pow_le_pow_left hx 2)
  have hm : r ≤ n*t := by
    have hv' := Nat.mul_le_mul_right (2*b+x) hv
    by_contra! hh
    have hl := Nat.mul_le_mul_right (2*b+x) (show n*t+1 ≤ r by omega)
    split at hv'
    · nlinarith only [hl,hv',hr,hi,hb,Nat.zero_le x]
    next h =>
      have hl' : n ≤ 3 := by omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hl' (show a ≤ 3 by omega))
        (Nat.pow_le_pow_left (show x ≤ 3 by omega) 2)
      nlinarith only [hl,hv',hr,hm,hb,Nat.zero_le x]
  have h₁ : t*((n-1)+(b+b+a-3))+a ≤ b*b*a := by
    let z := (n-1)+(b+b+a-3)
    have hd : z+1=2*b+x := by unfold z;omega
    have hu' := Nat.mul_le_mul_right z hu
    have h₅ := Nat.mul_le_mul_left b ha
    have h₆ := Nat.mul_le_mul h₄ hx
    have h₈ := congrArg (fun y => (2*a*b+2)*y) hd
    change t*z+a ≤ _
    nlinarith only [hu',h₅,h₆,h₈,congrArg (fun y => a*x*y) hd,hb,hx,h₄,
      Nat.zero_le (a*x*x)]
  refine ⟨t,ht,hm,(Nat.le_div_iff_mul_le (by omega : 0 < b+b+a-2)).mpr ?_,h₁⟩
  exact (Nat.mul_le_mul_left t (show b+b+a-2 ≤ n-1+(b+b+a-3) by omega)).trans (by omega)

end RankCompetition.TR05.Jet.Twin
