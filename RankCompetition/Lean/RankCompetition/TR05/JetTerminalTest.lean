module

public import RankCompetition.TR05.JetTerminalViews
public import RankCompetition.TR05.JetTerminalCycle

/-!
The auxiliary observations of one source and the actual terminal row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RankCompetition.TR05.Jet.Terminal

open Circuit

def Cycle.test {I A B : Type} (D : Cycle I) (a : ℕ) (i : I) (z : I → Seed A B) :=
  trial (D.n i) (D.n (D.f i)) (D.n (D.last i))
    (D.excess a i) (D.excess a (D.f i)) (z i) (z (D.f i)) (z (D.last i))

end RankCompetition.TR05.Jet.Terminal
