module

public import RankCompetition.TR05.JetClusterBatch

/-!
Exact floor inequalities on the first odd edge.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

def Cut (A q s : ℕ) : Prop :=
  s = A*(2*q+1)*(2*q+A)/(2*q+1+(2*q+A)+(A-2)) - A*q

theorem fraction (ha : 6 ≤ A) (hs : Cut A q s) :
    s*(4*q+2*A-1) ≤ A*(3*q+A) ∧ A*(3*q+A) < (s+1)*(4*q+2*A-1) := by
  let d := 4*q+2*A-1
  have hd : 0 < d := by unfold d; omega
  have he : d+1=4*q+2*A := by unfold d; omega
  have hm : A*(2*q+1)*(2*q+A) = A*q*d + A*(3*q+A) := by
    have h := congrArg (fun t => A*q*t) he
    nlinarith only [h]
  unfold Cut at hs
  rw [show 2*q+1+(2*q+A)+(A-2)=d by omega,hm] at hs
  have hr : (A*q*d+A*(3*q+A))/d = A*q+s := by
    have h : A*q ≤ (A*q*d+A*(3*q+A))/d :=
      (Nat.le_div_iff_mul_le hd).mpr (Nat.le_add_right ..)
    omega
  have h₁ := Nat.div_mul_le_self (A*q*d+A*(3*q+A)) d
  have h₂ : A*q*d+A*(3*q+A) < (A*q*d+A*(3*q+A))/d*d+d := Nat.lt_div_mul_add hd
  rw [hr,add_mul] at h₁ h₂
  change s*d ≤ _ ∧ _ < (s+1)*d
  rw [Nat.succ_mul s d]
  omega

theorem range (ha : 6 ≤ A) (hq : 42 ≤ q) (hs : Cut A q s) :
    A < 2*s ∧ 4*s < 3*A := by
  obtain ⟨hl,hu⟩ := fraction ha hs
  let d := 4*q+2*A-1
  have he : d+1=4*q+2*A := by unfold d; omega
  have hm := congrArg (fun t => A*t) he
  change s*d ≤ _ at hl
  change _ < (s+1)*d at hu
  constructor
  · refine Nat.lt_of_mul_lt_mul_right (show A*d < 2*s*d from ?_)
    nlinarith
  · refine Nat.lt_of_mul_lt_mul_right (show 4*s*d < 3*A*d from ?_)
    nlinarith

structure Bounds (A q s : ℕ) : Prop where
  ha : 6 ≤ A
  hab : A ≤ 2*q+1
  hq : 42 ≤ q
  pos : A < 2*s
  short : 4*s < 3*A
  count : 4*s ≤ 2*A+q
  small : 7*s ≤ 5*A
  narrow : 2*q+1 < 3*A → 16*s ≤ 11*A
  dense : 2*A < 3*s → A ≤ q+1

theorem bounds (ha : 6 ≤ A) (hab : A ≤ 2*q+1) (hq : 42 ≤ q) (hs : Cut A q s)
    (hk : q < 3*A) : Bounds A q s := by
  obtain ⟨hl,_⟩ := fraction ha hs
  obtain ⟨h₀,h₁⟩ := range ha hq hs
  let d := 4*q+2*A-1
  have hd : 0 < d := by unfold d; omega
  have he : d+1=4*q+2*A := by unfold d; omega
  have hm := congrArg (fun t => A*t) he
  have hn := congrArg (fun t => q*t) he
  change s*d ≤ _ at hl
  refine ⟨ha,hab,hq,h₀,h₁,?_,?_,?_,?_⟩
  · suffices 4*s*d < (2*A+q+1)*d by have := Nat.lt_of_mul_lt_mul_right this; omega
    have := Nat.mul_le_mul_left q hab
    nlinarith
  · suffices 7*s*d < (5*A+1)*d by have := Nat.lt_of_mul_lt_mul_right this; omega
    have hp : q+1 ≤ 3*A := hk
    nlinarith
  · intro h
    suffices 16*s*d < (11*A+1)*d by have := Nat.lt_of_mul_lt_mul_right this; omega
    have hp : 2*q+2 ≤ 3*A := h
    nlinarith
  · intro h
    have ht := Nat.mul_lt_mul_of_pos_right h hd
    have hj : 2*d < 3*(3*q+A) := by
      refine Nat.lt_of_mul_lt_mul_left (show A*(2*d) < A*(3*(3*q+A)) from ?_)
      nlinarith only [ht,hl]
    omega

end RankCompetition.TR05.Jet.Cluster.MidOdd
