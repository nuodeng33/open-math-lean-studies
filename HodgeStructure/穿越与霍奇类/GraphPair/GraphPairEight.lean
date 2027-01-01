import GraphPairPair

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

set_option maxHeartbeats 600000 in
theorem eight [FiniteDimensional ℚ V] (q : Form V) (hv : Module.finrank ℚ V = 2)
    {x y z s : ℚ} (he : x^2+y^2+z^2 = s^2-4) :
    outcome (form (both q) 1) s 2 8 :=
  double_case (V := V × V) (n := 2+2) (q := both q) (J := turn (V := V))
    (double_dimension hv) (turn_skew q) (turn_square (V := V)) he

theorem all_scales [FiniteDimensional ℚ V] {q : Form V} {J : Module.End ℚ V}
    (hv : Module.finrank ℚ V = 2) (hj : Skew q J) (hs : Square J 1)
    (S : Set ℚ) (hsq : ∀ s ∈ S, ∃ x y z : ℚ, x^2+y^2+z^2 = s^2-4) :
    ∀ s ∈ S, outcome (form q 1) s 2 4 ∧ outcome (form (both q) 1) s 2 8 := by
  intro s ht
  obtain ⟨x,y,z,h⟩ := hsq s ht
  exact ⟨four hv hj hs h,eight q hv h⟩

end GraphPair
