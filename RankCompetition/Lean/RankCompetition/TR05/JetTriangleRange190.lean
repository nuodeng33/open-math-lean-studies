module

public import RankCompetition.TR05.JetTriangleBand

/-!
Row sizes 190 through 199. The checked intervals contain 12733 triples.
Uniform rules handle all but 0 triples. Explicit entries are consumed
in decreasing order of row size, the two residual widths and the short axis.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Triangle

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem range190 : Covered 190 200 :=
  check (lo:=190) (n:=10) (ws:=[]) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle
