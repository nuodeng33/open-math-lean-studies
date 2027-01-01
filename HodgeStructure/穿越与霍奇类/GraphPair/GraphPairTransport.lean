import GraphPairRotation

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def Good (q : Form V) (F G : Module.End ℚ (V × V)) (s a : ℚ) :=
  Sim (both q) F (s^2) ∧ Sim (both q) G (s^2) ∧
    F - G = gap a ∧ (F-G)^2 = 0 ∧
    Module.finrank ℚ (LinearMap.range (F-G)) = Module.finrank ℚ V

theorem good_of_slides {q : Form V} {A : Module.End ℚ V} {a s : ℚ} (ha : a ≠ 0)
    (h : Sim q (slide A a) (s^2) ∧ Sim q (slide A (-a)) (s^2)) :
    Good q (change (slide A a) s) (change (slide A (-a)) s) s a := by
  refine ⟨change_sim h.1,change_sim h.2,changes A s a,?_,?_⟩
  · rw [changes,vanishes]
  · rw [changes,gap_rank ha]

end GraphPair
