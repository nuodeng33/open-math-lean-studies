import BalanceSigns

namespace ExactEdges
open JointSlope Finset
noncomputable section


def slack (a b x u v : ℝ) :=
    (a-b)*((-b)*u^2+a*v^2) - a*(-b)*(a-b)*x

theorem edge_decomposition (a b x u v : ℝ) :
    slack a b x u v =
      (b*u+a*v)^2 + a*(-b)*((u+v)^2-(a-b)*x) := by
  unfold slack; ring

theorem residual {a b x u v : ℝ} (ha : 0 < a) (hb : b < 0)
    (hp : (a-b)*x ≤ (u+v)^2) :
    0 ≤ slack a b x u v := by
  rw [edge_decomposition]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg ha.le (neg_pos.mpr hb).le) (sub_nonneg.mpr hp))

theorem residual_zero {a b x u v : ℝ} (ha : 0 < a) (hb : b < 0)
    (hp : (a-b)*x ≤ (u+v)^2) (he : slack a b x u v = 0) :
    (a-b)*x = (u+v)^2 ∧ b*u+a*v = 0 := by
  rw [edge_decomposition] at he
  have hn := mul_pos ha (neg_pos.mpr hb)
  have hu := mul_nonneg hn.le (sub_nonneg.mpr hp)
  have hl : a*(-b)*((u+v)^2-(a-b)*x) = 0 := by linarith [sq_nonneg (b*u+a*v)]
  refine ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left hn.ne')).symm, ?_⟩
  nlinarith [sq_nonneg (b*u+a*v)]

end
end ExactEdges
