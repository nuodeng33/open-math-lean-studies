import GraphPairEight

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem weighted_pair {q : Form V} {J : Module.End ℚ V} {b c h a x y z s : ℚ}
    (hj : Skew q J) (hb : Square J b)
    (hrep : c * (length b h x y z + a^2) = s^2) :
    let g := form q h
    let A := plane J h x y z
    (∀ v w, c * g (slide A a v) (slide A a w) = s^2 * g v w) ∧
    (∀ v w, c * g (slide A (-a) v) (slide A (-a) w) = s^2 * g v w) ∧
    (∀ v, slide A a v - slide A (-a) v = (2*a) • v) := by
  dsimp only
  have hu := slide_sim (plane_skew hj h x y z) (plane_square hb h x y z)
  refine ⟨fun v w => ?_,fun v w => ?_,slide_diff _ a⟩
  · rw [hu a v w,← mul_assoc,hrep]
  · rw [hu (-a) v w,neg_sq,← mul_assoc,hrep]

end GraphPair
