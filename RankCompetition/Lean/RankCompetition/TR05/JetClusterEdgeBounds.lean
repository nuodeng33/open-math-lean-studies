module

public import RankCompetition.TR05.JetClusterData

/-!
Bound the residual length for either parity of the second dimension.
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
/-- Exact numerical range of the last admissible length when the last
dimension is one unit beyond the triangle condition. -/
theorem edge_bounds (ha : 6 ≤ a) (hb : 2*a ≤ b) {m : ℕ}
    (hm : m=a*b*(b+(a-1))/(b+(b+(a-1))+(a-2))) :
    a*b < 2*m ∧ 4*m < 2*(a*b)+a := by
  let D := b+(b+(a-1))+(a-2)
  let P := a*b*(b+(a-1))
  have hd : 0 < D := by unfold D;omega
  have he : 2*P = a*b*D + a*b := by
    rw [show 2*P=a*b*(2*(b+(a-1))) by unfold P;ring,
        show 2*(b+(a-1))=D+1 by unfold D;omega,mul_add,mul_one]
  have hn : 2*D ≤ a*b := by
    have := Nat.mul_le_mul_right b ha
    unfold D
    omega
  have hl : m*D ≤ P := by rw [hm]; exact Nat.div_mul_le_self P D
  have hu : P < (m+1)*D := by
    rw [hm]
    rw [mul_comm _ D]
    exact Nat.lt_mul_div_succ _ hd
  constructor
  · by_contra! h
    nlinarith only [hu,he,hn,Nat.mul_le_mul_right D h]
  apply Nat.lt_of_mul_lt_mul_right (a:=D)
  have hw : 2*b < D := by unfold D;omega
  nlinarith only [he,hl,Nat.mul_lt_mul_of_pos_left hw (by omega : 0<a)]

end Cluster

end RankCompetition.TR05.Jet
