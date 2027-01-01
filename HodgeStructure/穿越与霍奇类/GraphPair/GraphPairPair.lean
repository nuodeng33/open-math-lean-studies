import GraphPairRank

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def outcome (q : Form V) (s a : ℚ) (d : ℕ) : Prop :=
  ∃ F G : Module.End ℚ (V × V), Good q F G s a ∧
    Module.finrank ℚ (LinearMap.range (F - G)) = d

set_option maxHeartbeats 650000 in
theorem double_case [FiniteDimensional ℚ V] {n : ℕ} {q : Form V} {J : Module.End ℚ V}
    (hv : Module.finrank ℚ V = n) (hj : Skew q J) (hs : Square J 1)
    {x y z s : ℚ} (he : x^2+y^2+z^2 = s^2-4) :
    outcome (form q 1) s 2 (n+n) := by
  let A := plane J 1 x y z
  refine ⟨change (slide A 2) s,change (slide A (-2)) s,?_,?_⟩
  · exact good_of_slides (A := A) two_ne_zero (cm_pair hj hs he)
  rw [changes,gap_rank (by norm_num : (2 : ℚ) ≠ 0)]
  exact double_dimension hv

theorem four [FiniteDimensional ℚ V] {q : Form V} {J : Module.End ℚ V}
    (hv : Module.finrank ℚ V = 2) (hj : Skew q J) (hs : Square J 1)
    {x y z s : ℚ} (he : x^2+y^2+z^2 = s^2-4) :
    outcome (form q 1) s 2 4 := double_case hv hj hs he

end GraphPair
