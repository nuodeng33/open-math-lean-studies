import GraphPairUnit

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable {q : Form V} {J : Module.End ℚ V} {b : ℚ}

theorem plane_pair (hj : Skew q J) (hs : Square J b)
    {h x y z a s : ℚ} (he : length b h x y z + a^2 = s^2) :
    Sim (form q h) (slide (plane J h x y z) a) (s^2) ∧
    Sim (form q h) (slide (plane J h x y z) (-a)) (s^2) := by
  have hu := slide_sim (plane_skew hj h x y z) (plane_square hs h x y z)
  exact ⟨he ▸ hu a,by simpa only [neg_sq,he] using hu (-a)⟩

theorem cm_pair (hj : Skew q J) (hs : Square J 1)
    {x y z s : ℚ} (he : x^2 + y^2 + z^2 = s^2 - 4) :
    Sim (form q 1) (slide (plane J 1 x y z) 2) (s^2) ∧
    Sim (form q 1) (slide (plane J 1 x y z) (-2)) (s^2) :=
  plane_pair hj hs (by unfold length; linarith)

end GraphPair
