module

public import RankCompetition.TR05.SmallCheck
public import RankCompetition.TR05.Seed2_2_2_2_3
public import RankCompetition.TR05.Seed2_2_2_3_4
public import RankCompetition.TR05.Seed2_2_3_3_5
public import RankCompetition.TR05.Seed2_2_3_4_6
public import RankCompetition.TR05.Seed2_2_3_6_7
public import RankCompetition.TR05.Seed2_2_4_4_7
public import RankCompetition.TR05.Seed2_2_4_5_8
public import RankCompetition.TR05.Seed2_2_4_7_9
public import RankCompetition.TR05.Seed2_2_5_5_9
public import RankCompetition.TR05.Seed2_3_3_3_6
public import RankCompetition.TR05.Seed2_3_3_4_8
public import RankCompetition.TR05.Seed2_3_3_5_9
public import RankCompetition.TR05.Seed2_3_4_4_9
public import RankCompetition.TR05.Seed3_3_3_3_9

/-! Complete list of certificates needed below the cutoff at order 4. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Radix.Order4

def table : Table 4 := [
  (![2,2,2,2],1),
  (![2,2,2,3],2),
  (![2,2,3,3],3),
  (![2,2,3,4],4),
  (![2,2,3,6],5),
  (![2,2,4,4],5),
  (![2,2,4,5],6),
  (![2,2,4,7],7),
  (![2,2,5,5],7),
  (![2,3,3,3],4),
  (![2,3,3,4],6),
  (![2,3,3,5],7),
  (![2,3,4,4],7),
  (![3,3,3,3],7)]

theorem valid : ∀ p ∈ table, Ranked p.1 p.2 := by
  intro p hp
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Seed2_2_2_2_3.rank
  · exact Seed2_2_2_3_4.rank
  · exact Seed2_2_3_3_5.rank
  · exact Seed2_2_3_4_6.rank
  · exact Seed2_2_3_6_7.rank
  · exact Seed2_2_4_4_7.rank
  · exact Seed2_2_4_5_8.rank
  · exact Seed2_2_4_7_9.rank
  · exact Seed2_2_5_5_9.rank
  · exact Seed2_3_3_3_6.rank
  · exact Seed2_3_3_4_8.rank
  · exact Seed2_3_3_5_9.rank
  · exact Seed2_3_4_4_9.rank
  · exact Seed3_3_3_3_9.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : complete table 9 = true := by decide +kernel

end RankCompetition.TR05.Radix.Order4
