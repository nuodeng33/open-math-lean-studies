module

public import RankCompetition.TR05.JetClusterPackedAll
public import RankCompetition.TR05.JetClusterEdgeWide
public import RankCompetition.TR05.JetClusterMidEven
public import RankCompetition.TR05.JetClusterMidOdd

/-!
The entire first layer outside the triangle when the short side is at least six.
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
theorem edge_all {a b : ℕ} (ha : 6 ≤ a) (hab : a ≤ b) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin a) T),
      D.Ready b (b+a-1) (a*b*(b+a-1)/(a+b+(b+a-1)-2)) := by
  by_cases hw : 6*a ≤ b
  · rw [show b+a-1=b+(a-1) by omega,
        show a+b+(b+(a-1))-2=b+(b+(a-1))+(a-2) by omega]
    exact edge_wide ha hw rfl
  by_cases hb : b<84
  · exact Packed.edge_table a b (by omega) hb ha hab (by omega)
  rw [show a+b+(b+a-1)-2=b+(b+a-1)+(a-2) by omega]
  let q := b/2
  have hq : 42 ≤ q := by unfold q;omega
  rcases (show b=2*q ∨ b=2*q+1 by unfold q;omega) with h|h
  · rw [h]
    have h₁ : a*q ≤ a*(2*q)*(2*q+a-1)/(2*q+(2*q+a-1)+(a-2)) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      calc
        _ ≤ a*q*(2*(2*q+a-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have H := edge_mid_even ha (by omega : a≤2*q) hq rfl
    rwa [Nat.add_sub_of_le h₁] at H
  rw [h,show 2*q+1+a-1=2*q+a by omega]
  exact edge_mid_odd_rank ha (by omega) hq

end Cluster

end RankCompetition.TR05.Jet
