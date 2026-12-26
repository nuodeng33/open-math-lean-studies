module

public import Fourteen.Obstruction
public import Fourteen.Real
public import Fourteen.Transfer

@[expose] public section
set_option autoImplicit false

namespace NonrationalFourPolytopes

/-- A nonrational four-polytope with fourteen vertices. -/
theorem fourteen : 14 ∈ vertexCounts :=
  Fourteen.transfer Fourteen.real_model Fourteen.no_rational

end NonrationalFourPolytopes
