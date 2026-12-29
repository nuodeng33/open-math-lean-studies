module

public import RankCompetition.TR05.JetClusterEven
public import RankCompetition.TR05.JetClusterOdd
public import RankCompetition.TR05.JetClusterData

/-!
The exact integer dimension bound on the first diagonal outside the triangle condition in the five-row case.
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
theorem edge_ready (b : ℕ) (hb : 5≤b) (he : b≠7) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin 5) T),
      D.Ready b (b+4) (5*b*(b+4)/(b+(b+4)+3)) := by
  let q := b/2
  rcases (show b=2*q ∨ b=2*q+1 by unfold q;omega) with h|h
  · have hq : 3≤q := by omega
    rw [h]
    have hd : 5*(2*q)*(2*q+4)/(2*q+(2*q+4)+3) = 5*q+(if 7≤q then 1 else 0) := by
      split <;> apply Nat.div_eq_of_lt_le <;> nlinarith
    rw [hd]
    exact even_edge hq
  have hq : 2≤q := by omega
  rw [h,show 2*q+1+4=2*q+5 by omega]
  have hd : 5*(2*q+1)*(2*q+5)/(2*q+1+(2*q+5)+3)=5*q+3 := by
    apply Nat.div_eq_of_lt_le <;> nlinarith
  rw [hd]
  exact odd_edge hq (by omega)

end Cluster

end RankCompetition.TR05.Jet
