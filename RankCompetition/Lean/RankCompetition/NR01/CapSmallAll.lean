module

public import RankCompetition.NR01.CapSmallGroup000
public import RankCompetition.NR01.CapSmallGroup010
public import RankCompetition.NR01.CapSmallGroup020
public import RankCompetition.NR01.CapSmallGroup030
public import RankCompetition.NR01.CapSmallGroup040
public import RankCompetition.NR01.CapSmallGroup050
public import RankCompetition.NR01.CapSmallGroup060
public import RankCompetition.NR01.CapSmallGroup070
public import RankCompetition.NR01.CapSmallGroup080
public import RankCompetition.NR01.CapSmallGroup090
public import RankCompetition.NR01.CapSmallGroup100
public import RankCompetition.NR01.CapSmallGroup110
public import RankCompetition.NR01.CapSmallGroup120
public import RankCompetition.NR01.CapSmallGroup130

/-!
Exclude all candidate families with forty vertices, for both polygon orders.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem covered40 : Gone 0 139 :=
  (Gone.join (b := 70)
    (Gone.join (b := 30)
    (Gone.join (b := 10)
    gone000
    (Gone.join (b := 20)
    gone010
    gone020))
    (Gone.join (b := 50)
    (Gone.join (b := 40)
    gone030
    gone040)
    (Gone.join (b := 60)
    gone050
    gone060)))
    (Gone.join (b := 100)
    (Gone.join (b := 80)
    gone070
    (Gone.join (b := 90)
    gone080
    gone090))
    (Gone.join (b := 120)
    (Gone.join (b := 110)
    gone100
    gone110)
    (Gone.join (b := 130)
    gone120
    gone130))))

end RankCompetition.NR01.Odd.Ten.Verify
