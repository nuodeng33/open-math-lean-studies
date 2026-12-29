module

public import RankCompetition.TR05.JetClusterMidEvenData

/-! The integer bound controls the number of private receiving rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven

variable {A q s : ℕ}

def margin (A q : ℕ) := 2*q+(2*q+A-1)+(A-2)

theorem digits (ha : 6 ≤ A) (hq : 42 ≤ q)
    (hs : s=A*(2*q)*(2*q+A-1)/margin A q - A*q) :
    0 < s ∧ 4*s < A ∧ s*margin A q ≤ A*q := by
  let P := A*(2*q)*(2*q+A-1)
  let D := margin A q
  have hD : D+3=4*q+2*A := by unfold D margin;omega
  have hp : 0 < D := by omega
  have he : P=A*q*D+A*q := by
    have h : 2*(2*q+A-1)=D+1 := by omega
    exact (show P=A*q*(2*(2*q+A-1)) by unfold P;ring).trans (by rw [h,mul_add,mul_one])
  have hg : D ≤ A*q := by
    nlinarith only [hD,ha,hq,Nat.sub_add_cancel ha,
      Nat.mul_le_mul_left (A-6) hq,show (A-6)*q+6*q=A*q by rw [← add_mul,Nat.sub_add_cancel ha]]
  have hd : A*q+1 ≤ P/D := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [he,add_mul,one_mul]
    omega
  change s = P/D-A*q at hs
  have hu : (s+A*q)*D ≤ P := by
    rw [show s+A*q=P/D by omega]
    exact Nat.div_mul_le_self P D
  have ht : s*D ≤ A*q := by rw [add_mul,he] at hu;omega
  refine ⟨by omega,?_,ht⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=D)
  nlinarith only [ht,Nat.mul_lt_mul_of_pos_left (show 4*q < D by omega) (show 0<A by omega)]

theorem make_range (ha : 6 ≤ A) (hb : A ≤ 2*q) (hq : 42 ≤ q)
    (hs : s=A*(2*q)*(2*q+A-1)/margin A q - A*q) (ho : q < 3*A) : Range A q s := by
  obtain ⟨hp,_,ht⟩ := digits ha hq hs
  have hD : margin A q+3=4*q+2*A := by unfold margin;omega
  have hd : 0 < margin A q := by omega
  have hu (j : ℕ) (h : A < j*s) : margin A q < j*q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    nlinarith only [Nat.mul_lt_mul_of_pos_right h hd,Nat.mul_le_mul_left j ht]
  refine ⟨ha,hq,hb,ho,hp,?_,?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hd
    nlinarith only [ht,Nat.mul_le_mul_left A (show 9*q ≤ 2*margin A q by omega)]
  · have hh : 4*s < q+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=margin A q)
      nlinarith only [ht,ha,hq,hD,congrArg (fun d => q*d) hD,Nat.mul_le_mul_left q hb]
    omega
  · have := hu 5 h
    omega
  · have := hu 6 h
    omega
  have := hu 7 h
  omega

end RankCompetition.TR05.Jet.Cluster.MidEven
