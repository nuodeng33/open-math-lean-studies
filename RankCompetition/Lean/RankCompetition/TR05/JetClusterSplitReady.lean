module

public import RankCompetition.TR05.JetClusterSplitSize
public import RankCompetition.TR05.JetClusterSplitCycle

/-!
A floor test and a sufficient quadratic estimate uniform in the three dimensions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Split
variable {q L M : ℕ}

def Enough (a b c : ℕ) : Prop :=
  ∃ L M : ℕ, a+b-3 < (L+1)^2 ∧ L<M^2+M ∧ L+M+2 ≤ a*b/(a+b+c-2)

theorem realize (ha : 6 ≤ a) (hab : a ≤ b) (hc : a+b ≤ c+1) (he : Enough a b c) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin c) T), D.Ready a b (a*b*c/(a+b+c-2)) := by
  let r := a*b*c/(a+b+c-2)
  let t := a*b/(a+b+c-2)
  have hx : r/c=t := by
    unfold r t
    rw [Nat.div_div_eq_div_mul,Nat.mul_div_mul_right _ _ (by omega : 0<c)]
  have h₁ : t*c ≤ r := by rw [← hx];exact Nat.div_mul_le_self _ _
  have h₂ : r < (t+1)*c := by
    rw [← hx,Nat.succ_mul]
    exact Nat.lt_div_mul_add (by omega : 0<c)
  obtain ⟨L,M,hl,hm,ht⟩ := he
  obtain ⟨h₃,h₄⟩ := room ha hab hc (Nat.div_mul_le_self _ _) hl (by omega : L+2 ≤ t)
  exact cyclic h₃ h₄ (by omega) ht hl hm (Nat.div_mul_le_self _ _) h₁ h₂

theorem scaled (hq : 20 ≤ q) (hh : 2*(a+b-3) ≤ (q+1)^2)
    (hd : q ≤ a*b/(a+b+c-2)) : Enough a b c := by
  let L := Nat.sqrt (a+b-3)
  have hL : L*L ≤ a+b-3 := Nat.sqrt_le _
  have h₁ : 7*L < 5*(q+1) := by
    by_contra! h
    have h₂ := Nat.pow_le_pow_left h 2
    nlinarith only [hh,hL,h₂,show 0<q by omega]
  let M := q-L-2
  have h₂ : 4 ≤ M := by unfold M;omega
  have h₃ : 2*L ≤ 5*(M+3) := by unfold M;omega
  refine ⟨L,M,?_,?_,by unfold M;omega⟩
  · rw [sq]
    exact Nat.lt_succ_sqrt _
  nlinarith only [h₂,h₃]

end Split

end Cluster

end RankCompetition.TR05.Jet
