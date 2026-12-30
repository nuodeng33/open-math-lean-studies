import KSFinalQuarticCoefficients

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


theorem hasScale_mul (G : Energy ℚ QMat) {a b : QMat} {r s : ℚ}
    (ha : hasScale G a r) (hb : hasScale G b s) : hasScale G (a*b) (r*s) := by
  intro z
  constructor
  · rw [mul_assoc,(ha _).1,(hb _).1,mul_assoc]
  · rw [← mul_assoc,(hb _).2,(ha _).2,mul_comm r s,mul_assoc]

theorem scale_all (hd : 0 < d) : ∃ G : Energy ℚ QMat,
    hasScale G (P d) 1 ∧ hasScale G (U d 0 * V d 0) d ∧
    hasScale G (U d 1 * V d 1) 1 ∧ hasScale G (U d 2 * V d 2) 1 := by
  obtain ⟨G,hg⟩ := (family hd.ne').left_right_exists
  have hh (i : Fin 8) : hasScale G (eV d i) |nuV d i| :=
    fun z => ⟨hg (.inl i) z z,hg (.inr i) z z⟩
  have h (i : Fin 3) : hasScale G (U d i * V d i) (weight3 d i) := by
    obtain ⟨_,_,hx,hy⟩ := sample_weights d i
    have ho : 0 < weight3 d i := by unfold weight3;split <;> positivity
    have ht := hasScale_mul G (hh (negFirst i)) (hh (negLast i))
    rw [hx,hy,abs_neg,abs_neg,abs_one,abs_of_pos ho,mul_one] at ht
    exact ht
  refine ⟨G,?_,h 0,h 1,h 2⟩
  obtain ⟨ha,hb,_,_⟩ := sample_weights d 0
  have ht := hasScale_mul G (hh 1) (hh 2)
  rw [ha,hb,abs_one,mul_one] at ht
  exact ht

theorem main_axis (hd : 0 < d) (p : Parameters d) (z : QMat)
    (h : intertwines ℝ d (X p) (Y p) z) : P d*z=z*P d := by
  obtain ⟨G,h1,h2,h3,h4⟩ := scale_all hd
  apply dominant G (P d) (smallPart p) z (p.a*p.c) (P_sq d) h1
    (constant_fixed p) _ (parts p z h).1
  intro w hw
  have hpos : 0 < G.sq w := G.pos _ hw
  apply lt_of_le_of_lt (br_small G _ _ _ p.b p.e h2 h3 h4 w)
  exact mul_lt_mul_of_pos_right (by linarith [p.dominates,sq_nonneg (p.a*p.c)]) hpos

end Quartic
end
end KSFinal
