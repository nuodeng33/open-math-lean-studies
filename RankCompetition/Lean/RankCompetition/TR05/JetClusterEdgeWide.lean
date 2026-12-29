module

public import RankCompetition.TR05.JetClusterEdgeBounds
public import RankCompetition.TR05.JetClusterEdgeOdd
public import RankCompetition.TR05.JetClusterEdgeEven

/-!
Either parity at the upper rank allowed by dimension.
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
theorem edge_wide (ha : 6 ≤ a) (hb : 6*a ≤ b) {m : ℕ}
    (hm : m=a*b*(b+(a-1))/(b+(b+(a-1))+(a-2))) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin a) T), D.Ready b (b+(a-1)) m := by
  obtain ⟨hl,hu⟩ := edge_bounds ha (by omega) hm
  let q := b/2
  let s := m - a*q
  have hq : 3*a ≤ q := by unfold q;omega
  rcases (show b=2*q ∨ b=2*q+1 by unfold q;omega) with h|h
  · rw [h,show a*(2*q)=2*(a*q) by ring] at hl hu
    rw [h,show 2*q+(a-1)=2*q+a-1 by omega,show m=a*q+s by unfold s;omega]
    exact edge_even_three ha hq (by unfold s;omega) (by unfold s;omega)
  rw [h,show a*(2*q+1)=2*(a*q)+a by ring] at hl hu
  rw [h,show 2*q+1+(a-1)=2*q+a by omega,show m=a*q+s by unfold s;omega]
  exact edge_odd_three ha hq (by unfold s;omega) (by unfold s;omega)

end Cluster

end RankCompetition.TR05.Jet
