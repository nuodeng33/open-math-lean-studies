module

public import RankCompetition.TR05.BandCases
public import RankCompetition.TR05.Mod2_3_3_3_3_16
public import RankCompetition.TR05.Mod3_3_3_3_3_22
public import RankCompetition.TR05.Mod2_2_2_3_3_3_21
public import RankCompetition.TR05.Mod3_3_3_3_3_3_56
public import RankCompetition.TR05.Mod2_2_2_2_2_2_3_21

/-!
The five small-alphabet shapes requiring a direct minor, and the
joint check on every sorted list of sizes two and three up to order seven.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Search
variable {d a k t : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {l : List ℕ}

open RankCompetition.TR05.Radix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked3 : supported 3 ([] : Table 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked4 : supported 3 ([] : Table 4) = true := by decide +kernel

def table5 : Table 5 := [
  (![2,3,3,3,3], 14),
  (![3,3,3,3,3], 20)]

theorem valid5 : ∀ p ∈ table5, Ranked p.1 p.2 := by
  intro p hp
  simp only [table5,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact Mod2_3_3_3_3_16.rank
  · exact Mod3_3_3_3_3_22.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked5 : supported 3 table5 = true := by decide +kernel

def table6 : Table 6 := [
  (![2,2,2,3,3,3], 19),
  (![3,3,3,3,3,3], 54)]

theorem valid6 : ∀ p ∈ table6, Ranked p.1 p.2 := by
  intro p hp
  simp only [table6,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact Mod2_2_2_3_3_3_21.rank
  · exact Mod3_3_3_3_3_3_56.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked6 : supported 3 table6 = true := by decide +kernel

def table7 : Table 7 := [
  (![2,2,2,2,2,2,3], 19)]

theorem valid7 : ∀ p ∈ table7, Ranked p.1 p.2 := by
  intro p hp
  simp only [table7,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact Mod2_2_2_2_2_2_3_21.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked7 : supported 3 table7 = true := by decide +kernel

end Search

end RankCompetition.TR05.Confluence.Band
