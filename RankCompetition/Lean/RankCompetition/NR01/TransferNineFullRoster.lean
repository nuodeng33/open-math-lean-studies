module

public import RankCompetition.NR01.TransferNineRun0
public import RankCompetition.NR01.TransferNineRun1

/-! Every simple maximal slice is represented by one of
the 139 families. This is a containment statement and
does not require realizing every family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

theorem full_roster {W : Submodule ℝ Vector} {b : Vector} (F : NineSlice W b) : Listed W b := by
  let t : Bool → List (List ℕ) := fun a => if a then lookup1 else lookup0
  apply listed_of_sweep F t
  rintro (_|_)
  · exact Run0.done
  exact Run1.done

end RankCompetition.NR01.Odd.Nine
