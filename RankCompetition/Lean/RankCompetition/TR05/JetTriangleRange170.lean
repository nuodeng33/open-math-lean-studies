module

public import RankCompetition.TR05.JetTriangleBand

/-!
Row sizes 170 through 179. The checked intervals contain 12802 triples.
Uniform rules handle all but 5 triples. Explicit entries are consumed
in decreasing order of row size, the two residual widths and the short axis.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Triangle

private def tape170 : Tape := [
  14474012017382869198787327834383708102346000506133910792493065816785624772640,
  14474012017382869198787327834383708102346000506133910792493065816785624772640,
  14474012017382869198787327834383708102346000506133910792493065816785624772640,
  14474012017382869198787327834383708102346000506133910792493065816785624772640,
  14474012017382869198787327834383708102346000506133910792493065816785624772640]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem range170 : Covered 170 180 :=
  check (lo:=170) (n:=10) (ws:=tape170) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle
