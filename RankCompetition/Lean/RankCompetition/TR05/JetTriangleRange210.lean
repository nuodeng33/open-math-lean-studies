module

public import RankCompetition.TR05.JetTriangleBand

/-!
Row sizes 210 through 219. The checked intervals contain 12675 triples.
Uniform rules handle all but 0 triples. Explicit entries are consumed
in decreasing order of row size, the two residual widths and the short axis.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Triangle

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem range210 : Covered 210 220 :=
  check (lo:=210) (n:=10) (ws:=[]) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle
