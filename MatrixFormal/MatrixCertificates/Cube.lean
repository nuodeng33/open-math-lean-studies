import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! A coefficient certificate for parameter-dependent polynomial maps of a cube.
The parameter is fixed during contraction, so its exponent does not contribute
to the Lipschitz bound. The four state coordinates carry the sup metric. -/

namespace MatrixCertificates

open scoped NNReal

abbrev State := Fin 4 → ℝ

structure Term where
  coeff : ℚ
  parameterPower : ℕ
  «variables» : List (Fin 4)
  deriving Repr

def stateMonomial (x : State) : List (Fin 4) → ℝ
  | [] => 1
  | i :: indices => x i * stateMonomial x indices

def value (p : List Term) (u : ℝ) (x : State) : ℝ :=
  (p.map fun a => (a.coeff : ℝ) * u ^ a.parameterPower *
    stateMonomial x a.variables).sum

def mass (p : List Term) : ℚ := (p.map fun a => |a.coeff|).sum
def slope (p : List Term) : ℚ :=
  (p.map fun a => |a.coeff| * (a.variables.length : ℚ)).sum

private theorem monomial_bound (x : State) (hx : ∀ i, |x i| ≤ 1)
    (indices : List (Fin 4)) : |stateMonomial x indices| ≤ 1 := by
  induction indices with
  | nil => simp [stateMonomial]
  | cons i indices ih =>
    rw [stateMonomial, abs_mul]
    simpa using mul_le_mul (hx i) ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

private theorem monomial_change (x y : State)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (ids : List (Fin 4)) :
    |stateMonomial x ids - stateMonomial y ids| ≤ (ids.length : ℝ) * dist x y := by
  induction ids with
  | nil => simp [stateMonomial]
  | cons i ids ih =>
    have hi : |x i - y i| ≤ dist x y := by
      simpa [Real.dist_eq] using dist_le_pi_dist x y i
    have split : stateMonomial x (i :: ids) - stateMonomial y (i :: ids) =
        (x i - y i) * stateMonomial x ids +
          y i * (stateMonomial x ids - stateMonomial y ids) := by
      simp only [stateMonomial]
      ring
    rw [split]
    calc
      _ ≤ |(x i - y i) * stateMonomial x ids| +
            |y i * (stateMonomial x ids - stateMonomial y ids)| := abs_add_le _ _
      _ ≤ dist x y * 1 + 1 * ((ids.length : ℝ) * dist x y) := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul hi (monomial_bound _ hx _) (abs_nonneg _) (dist_nonneg))
          (mul_le_mul (hy i) ih (abs_nonneg _) (by norm_num))
      _ = _ := by simp [Nat.cast_add]; ring

private theorem scale_bound (a : Term) {u : ℝ} (hu : |u| ≤ 1) :
    |(a.coeff : ℝ) * u ^ a.parameterPower| ≤ (|a.coeff| : ℚ) := by
  rw [abs_mul, abs_pow]
  push_cast
  simpa using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (abs_nonneg u) hu (n := a.parameterPower)) (abs_nonneg (a.coeff : ℝ))

theorem value_bound (p : List Term) {u : ℝ} (hu : |u| ≤ 1) (x : State)
    (hx : ∀ i, |x i| ≤ 1) : |value p u x| ≤ (mass p : ℝ) := by
  induction p with
  | nil => simp [value, mass]
  | cons a p ih =>
    change |(a.coeff : ℝ) * u ^ a.parameterPower * stateMonomial x a.variables +
      value p u x| ≤ ((|a.coeff| + mass p : ℚ) : ℝ)
    rw [Rat.cast_add]
    apply (abs_add_le ..).trans
    apply add_le_add _ ih
    rw [abs_mul]
    simpa using mul_le_mul (scale_bound a hu) (monomial_bound _ hx _)
      (abs_nonneg _) (by positivity : (0 : ℝ) ≤ ((|a.coeff| : ℚ) : ℝ))

theorem value_change (p : List Term) {u : ℝ} (hu : |u| ≤ 1)
    (x y : State) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |value p u x - value p u y| ≤ (slope p : ℝ) * dist x y := by
  induction p with
  | nil => simp [value, slope]
  | cons a p ih =>
    have split : value (a :: p) u x - value (a :: p) u y =
        (a.coeff : ℝ) * u ^ a.parameterPower *
          (stateMonomial x a.variables - stateMonomial y a.variables) +
          (value p u x - value p u y) := by
      simp [value]
      ring
    rw [split]
    apply (abs_add_le ..).trans
    have h := mul_le_mul (scale_bound a hu) (monomial_change x y hx hy a.variables)
      (abs_nonneg _) (by positivity : (0 : ℝ) ≤ ((|a.coeff| : ℚ) : ℝ))
    rw [abs_mul]
    refine (add_le_add h ih).trans_eq ?_
    change _ = ((|a.coeff| * a.variables.length + slope p : ℚ) : ℝ) * _
    push_cast
    ring

/-- Rowwise coefficient bounds certify a fixed point for every real parameter
in the interval, including both endpoints. -/
theorem exists_cube_fixedPoint (rows : Fin 4 → List Term) (K : ℝ≥0)
    (hK : K < 1) (hMass : ∀ i, mass (rows i) ≤ 1)
    (hSlope : ∀ i, (slope (rows i) : ℝ) ≤ K)
    (u : ℝ) (hu : |u| ≤ 1) :
    ∃ w : State, (∀ i, |w i| ≤ 1) ∧ ∀ i, value (rows i) u w = w i := by
  let ball := Metric.closedBall (0 : State) 1
  let f : State → State := fun x i => value (rows i) u x
  have mem (x : State) : x ∈ ball ↔ ∀ i, |x i| ≤ 1 := by
    change dist x 0 ≤ 1 ↔ _
    simpa only [dist_zero_right, Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg (x := x) (by norm_num : (0 : ℝ) ≤ 1))
  have hf : Set.MapsTo f ball ball := by
    intro x hx
    exact (mem _).2 fun i => (value_bound (rows i) hu x ((mem x).1 hx)).trans
      (by exact_mod_cast hMass i)
  have hc : ContractingWith K (hf.restrict f ball ball) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ (K : ℝ) * dist (x : State) (y : State)
    apply (dist_pi_le_iff (by positivity)).2
    intro i
    rw [Real.dist_eq]
    exact (value_change _ hu x y ((mem _).1 x.property) ((mem _).1 y.property)).trans
      (mul_le_mul_of_nonneg_right (hSlope i) dist_nonneg)
  have h0 : (0 : State) ∈ ball := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨w, hw, hfw, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hf hc h0 (edist_ne_top _ _)
  exact ⟨w, (mem w).1 hw, fun i => congrFun hfw i⟩

end MatrixCertificates
