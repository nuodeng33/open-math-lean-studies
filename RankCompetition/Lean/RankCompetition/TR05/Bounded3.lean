module

public import RankCompetition.TR05.SmallCheck
public import RankCompetition.TR05.Seed3_4_4_5
public import RankCompetition.TR05.Seed3_4_5_6
public import RankCompetition.TR05.Seed3_5_6_7
public import RankCompetition.TR05.Seed3_5_7_8
public import RankCompetition.TR05.Seed3_6_6_8
public import RankCompetition.TR05.Seed3_6_7_9
public import RankCompetition.TR05.Seed4_4_4_6
public import RankCompetition.TR05.Seed4_4_5_7
public import RankCompetition.TR05.Seed4_4_6_8
public import RankCompetition.TR05.Seed4_4_8_9
public import RankCompetition.TR05.Seed4_5_5_8
public import RankCompetition.TR05.Seed4_5_6_9
public import RankCompetition.TR05.Seed5_5_5_9

/-! Complete list of certificates needed below the cutoff at order 3. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Radix.Order3

def table : Table 3 := [
  (![3,4,4],3),
  (![3,4,5],4),
  (![3,5,6],5),
  (![3,5,7],6),
  (![3,6,6],6),
  (![3,6,7],7),
  (![4,4,4],4),
  (![4,4,5],5),
  (![4,4,6],6),
  (![4,4,8],7),
  (![4,5,5],6),
  (![4,5,6],7),
  (![5,5,5],7)]

theorem valid : ∀ p ∈ table, Ranked p.1 p.2 := by
  intro p hp
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Seed3_4_4_5.rank
  · exact Seed3_4_5_6.rank
  · exact Seed3_5_6_7.rank
  · exact Seed3_5_7_8.rank
  · exact Seed3_6_6_8.rank
  · exact Seed3_6_7_9.rank
  · exact Seed4_4_4_6.rank
  · exact Seed4_4_5_7.rank
  · exact Seed4_4_6_8.rank
  · exact Seed4_4_8_9.rank
  · exact Seed4_5_5_8.rank
  · exact Seed4_5_6_9.rank
  · exact Seed5_5_5_9.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : complete table 9 = true := by decide +kernel

end RankCompetition.TR05.Radix.Order3
