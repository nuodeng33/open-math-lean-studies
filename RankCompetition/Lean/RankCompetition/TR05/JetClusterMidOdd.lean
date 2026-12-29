module

public import RankCompetition.TR05.JetClusterMidOddDense
public import RankCompetition.TR05.JetClusterMidOddSparse
public import RankCompetition.TR05.JetClusterEdgeOdd

/-!
Odd first edges with q at least 42. For q at least three times the
number of rows use one shared receiver. Otherwise the floor bounds
select whole packets or the construction with disjoint receiving intervals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster

/-- All the odd cases with q at least 42, with no upper bound on q.
In the middle range the high sources with high successors send their
packets to the low rows first. Once these rows fill, the other packets
use two or five high receivers each. -/
theorem edge_mid_odd {A q s : ℕ} (ha : 6 ≤ A) (hab : A ≤ 2*q+1) (hq : 42 ≤ q)
    (hs : s=A*(2*q+1)*(2*q+A)/(2*q+1+(2*q+A)+(A-2))-A*q) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin A) T),
      D.Ready (2*q+1) (2*q+A) (A*q+s) := by
  by_cases h : 3*A ≤ q
  · obtain ⟨hl,hu⟩ := MidOdd.range ha hq (show MidOdd.Cut A q s from hs)
    exact edge_odd_three ha h hl hu
  have H := MidOdd.bounds ha hab hq (show MidOdd.Cut A q s from hs) (by omega)
  by_cases hd : 2*A < 3*s
  · exact MidOdd.dense_ready H hd
  · exact H.sparse_ready (by omega)

/-- The same plan with the dimension bound displayed directly.
The remainder after subtracting A*q counts the rows of length q+1. -/
theorem edge_mid_odd_rank {A q : ℕ} (ha : 6 ≤ A) (hab : A ≤ 2*q+1) (hq : 42 ≤ q) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin A) T),
      D.Ready (2*q+1) (2*q+A) (A*(2*q+1)*(2*q+A)/(2*q+1+(2*q+A)+(A-2))) := by
  have hd : 0 < 2*q+1+(2*q+A)+(A-2) := by omega
  have h : A*q ≤ A*(2*q+1)*(2*q+A)/(2*q+1+(2*q+A)+(A-2)) := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    have he : (2*q+1+(2*q+A)+(A-2))+1=4*q+2*A := by omega
    have ht := congrArg (fun t => A*q*t) he
    nlinarith only [ht,Nat.zero_le (A*(3*q+A))]
  have hr := edge_mid_odd ha hab hq rfl
  rwa [Nat.add_sub_of_le h] at hr

end RankCompetition.TR05.Jet.Cluster
