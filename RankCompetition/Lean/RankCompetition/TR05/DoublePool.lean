module

public import RankCompetition.TR05.DoubleSearch
public import RankCompetition.TR05.Double334
public import RankCompetition.TR05.Double344
public import RankCompetition.TR05.Double444
public import RankCompetition.TR05.Double4444
public import RankCompetition.TR05.Double33334

/-!
Five exact base systems for the mixed-column recursion.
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

def pool : Library := [
  ([3,3,4], 2),
  ([3,4,4], 2),
  ([4,4,4], 3),
  ([4,4,4,4], 10),
  ([3,3,3,3,4], 14)]

theorem works : Works pool := by
  intro v hv
  simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact Double334.rank
  · exact Double344.rank
  · exact Double444.rank
  · exact Double4444.rank
  · exact Double33334.rank

end RankCompetition.TR05.Radix.Doubles
