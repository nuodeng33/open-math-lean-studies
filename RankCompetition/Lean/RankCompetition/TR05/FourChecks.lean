module

public import RankCompetition.TR05.DoubleResolve
public import RankCompetition.TR05.BandLow
public import RankCompetition.TR05.Mod3_3_4_4_13
public import RankCompetition.TR05.Mod2_2_4_4_4_21
public import RankCompetition.TR05.Mod3_3_3_4_4_33
public import RankCompetition.TR05.Mod3_4_4_4_4_51
public import RankCompetition.TR05.Mod2_2_2_3_3_4_26
public import RankCompetition.TR05.Mod2_2_2_2_2_2_4_25

/-!
Every sorted dimension list with sizes from two to four and
order below eight. Only the five mixed tests and listed direct
certificates supplement the analytic rank criteria.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Doubles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Confluence
variable {d h k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {p : Full n}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked3 : covered 4 ([] : Table 3) = true := by decide +kernel

def table4 : Table 4 := [
  (![3,3,4,4], 11)]

theorem valid4 : ∀ p ∈ table4, Ranked p.1 p.2 := by
  intro p hp
  simp only [table4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact Mod3_3_4_4_13.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked4 : covered 4 table4 = true := by decide +kernel

def table5 : Table 5 := [
  (![2,3,3,3,3], 14),
  (![3,3,3,3,3], 20),
  (![2,2,4,4,4], 19),
  (![3,3,3,4,4], 31),
  (![3,4,4,4,4], 49)]

theorem valid5 : ∀ p ∈ table5, Ranked p.1 p.2 := by
  intro p hp
  simp only [table5,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Mod2_3_3_3_3_16.rank
  · exact Mod3_3_3_3_3_22.rank
  · exact Mod2_2_4_4_4_21.rank
  · exact Mod3_3_3_4_4_33.rank
  · exact Mod3_4_4_4_4_51.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked5 : covered 4 table5 = true := by decide +kernel

def table6 : Table 6 := [
  (![2,2,2,3,3,3], 19),
  (![3,3,3,3,3,3], 54),
  (![2,2,2,3,3,4], 24)]

theorem valid6 : ∀ p ∈ table6, Ranked p.1 p.2 := by
  intro p hp
  simp only [table6,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Mod2_2_2_3_3_3_21.rank
  · exact Mod3_3_3_3_3_3_56.rank
  · exact Mod2_2_2_3_3_4_26.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked6 : covered 4 table6 = true := by decide +kernel

def table7 : Table 7 := [
  (![2,2,2,2,2,2,3], 19),
  (![2,2,2,2,2,2,4], 23)]

theorem valid7 : ∀ p ∈ table7, Ranked p.1 p.2 := by
  intro p hp
  simp only [table7,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact Mod2_2_2_2_2_2_3_21.rank
  · exact Mod2_2_2_2_2_2_4_25.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked7 : covered 4 table7 = true := by decide +kernel

end RankCompetition.TR05.Radix.Doubles
