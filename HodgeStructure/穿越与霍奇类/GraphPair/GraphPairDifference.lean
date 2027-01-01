import GraphPairMove

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def gap (a : ℚ) : Module.End ℚ (V × V) :=
  ((2*a) • (LinearMap.inr ℚ V V)).comp (LinearMap.fst ℚ V V)

theorem gap_eq (a : ℚ) (p : V × V) : gap a p = (0,(2*a) • p.1) := by
  simp [gap]

theorem changes (A : Module.End ℚ V) (s a : ℚ) :
    change (slide A a) s - change (slide A (-a)) s = gap a := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.sub_apply,change_eq,change_eq,gap_eq]
  ext <;> simp [slide_diff]

theorem vanishes (a : ℚ) : (gap (V := V) a) ^ 2 = 0 := by
  apply LinearMap.ext
  intro p
  rw [pow_two,mul_apply_eq_comp,gap_eq,gap_eq]
  simp

end GraphPair
