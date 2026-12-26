module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic

@[expose] public section

namespace Degree30Tools

open scoped NNReal
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- The input is an offset from the certificate center. The residual at the
center and the Lipschitz estimate are separate numerical obligations. -/
theorem exists_root_of_bounds {n : ℕ} (F : Vec n → Vec n) (y : Vec n)
    (T : Vec n →ₗ[ℝ] Vec n) (inj : Function.Injective T)
    {r a : ℝ} (hr : 0 ≤ r) (K : ℝ≥0) (hk : K < 1)
    (space : a + (K : ℝ)*r ≤ r)
    (center : ‖T (F 0 - y)‖ ≤ a)
    (change_bound : ∀ x z : Vec n, ‖x‖ ≤ r → ‖z‖ ≤ r →
      ∀ i, |(x i - T (F x - y) i) - (z i - T (F z - y) i)| ≤ K * dist x z) :
    ∃ x : Vec n, ‖x‖ ≤ r ∧ F x = y := by
  let H : Vec n → Vec n := fun x => x - T (F x - y)
  let ball := Metric.closedBall (0 : Vec n) r
  have mem (x : Vec n) : x ∈ ball ↔ ‖x‖ ≤ r := by
    change dist x 0 ≤ r ↔ _
    rw [dist_zero_right]
  have L (x z : Vec n) (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) :
      dist (H x) (H z) ≤ (K : ℝ) * dist x z := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq]
    exact change_bound x z hx hz i
  have h0 : ‖(0 : Vec n)‖ ≤ r := by simpa using hr
  have H0 : ‖H 0‖ ≤ a := by simpa only [H, zero_sub, norm_neg] using center
  have maps : Set.MapsTo H ball ball := by
    intro x hx
    apply (mem _).mpr
    calc
      ‖H x‖ ≤ dist (H x) (H 0) + ‖H 0‖ := by
        simpa only [dist_zero_right] using dist_triangle (H x) (H 0) 0
      _ ≤ K * dist x 0 + a := add_le_add (L x 0 ((mem _).mp hx) h0) H0
      _ ≤ K * r + a := by
        rw [dist_zero_right]
        exact add_le_add_left (mul_le_mul_of_nonneg_left ((mem _).mp hx) K.coe_nonneg) _
      _ ≤ r := by linarith
  have contraction : ContractingWith K (maps.restrict H ball ball) :=
    ⟨hk, LipschitzWith.of_dist_le_mul fun x z => L x z ((mem _).mp x.property) ((mem _).mp z.property)⟩
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contraction ((mem _).mpr h0) (edist_ne_top _ _)
  refine ⟨x, (mem _).mp hx, sub_eq_zero.mp (inj ?_)⟩
  rw [map_zero]
  change x - T (F x-y) = x at hfix
  exact sub_eq_self.mp hfix

/-- A bound on the sum of absolute values of a secant row controls its effect
on every simultaneous change of all coordinates in the sup metric. -/
theorem secant_bound {n : ℕ} (d x z : Vec n) :
    |∑ j, d j * (x j-z j)| ≤ (∑ j, |d j|) * dist x z := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using dist_le_pi_dist x z j) (abs_nonneg _)

end Degree30Tools
