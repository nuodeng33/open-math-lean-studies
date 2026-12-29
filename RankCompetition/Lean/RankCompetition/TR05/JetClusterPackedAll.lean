module

public import RankCompetition.TR05.JetClusterPackedList6
public import RankCompetition.TR05.JetClusterPackedList24
public import RankCompetition.TR05.JetClusterPackedList34
public import RankCompetition.TR05.JetClusterPackedList46
public import RankCompetition.TR05.JetClusterPackedList54
public import RankCompetition.TR05.JetClusterPackedList62
public import RankCompetition.TR05.JetClusterPackedList70
public import RankCompetition.TR05.JetClusterPackedList77

/-!
All 2,865 pairs in the bounded region.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Cluster.Packed

theorem edge_table : Covered 6 84 :=
  (((segment6.join segment24).join (segment34.join segment46)).join
    ((segment54.join segment62).join (segment70.join segment77)))

end RankCompetition.TR05.Jet.Cluster.Packed
