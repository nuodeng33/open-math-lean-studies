import MAISClipping
import Mathlib.Topology.Order.LocalExtr

/-!
# MAIS O48(2) on the full parameter space for two inputs and one hidden unit

Both witnesses have strictly negative hidden preactivation on the closed input
square. The same property holds on an open neighborhood in all seven parameters.
-/

open MeasureTheory Set
open scoped Topology

namespace MAIS.Alignment

noncomputable section

/-- The two encoder weights, hidden bias, two decoder weights, and two decoder biases. -/
abbrev Parameters := Fin 7 → ℝ

def hidden (p : Parameters) (x y : ℝ) : ℝ :=
  relu (p 0 * x + p 1 * y + p 2)

def reconstruct (p : Parameters) (x y : ℝ) : ℝ × ℝ :=
  (relu (p 3 * hidden p x y + p 5), relu (p 4 * hidden p x y + p 6))

def squaredError (p : Parameters) (x y : ℝ) : ℝ :=
  (x - (reconstruct p x y).1) ^ 2 + (y - (reconstruct p x y).2) ^ 2

/-- The original independent sparse-uniform population loss for this architecture. -/
def populationLoss (s : ℝ) (p : Parameters) : ℝ :=
  pairExpectation s (squaredError p)

/-- With one hidden unit, the minimum over nonzero encoder rows is that row's
alignment. The all-zero encoder has index one by the problem's convention. -/
def monosemanticity (p : Parameters) : ℝ :=
  if p 0 = 0 ∧ p 1 = 0 then 1 else max ((p 0) ^ 2) ((p 1) ^ 2) / ((p 0) ^ 2 + (p 1) ^ 2)

private def witness (a : ℝ) : Parameters := ![1, a, -3, 0, 0, 1 / 4, 1 / 4]

def alignedWitness : Parameters := witness 0

def mixedWitness : Parameters := witness 1

private theorem integral_congr_unit {f g : ℝ → ℝ} (h : ∀ x ∈ Icc 0 1, f x = g x) :
    (∫ x in 0..1, f x) = ∫ x in 0..1, g x :=
  intervalIntegral.integral_congr (by simpa only [uIcc_of_le zero_le_one] using h)

private theorem pairExpectation_congr_unit (s : ℝ) {f g : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, f x y = g x y) :
    pairExpectation s f = pairExpectation s g := by
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  unfold pairExpectation
  rw [h 0 hzero 0 hzero, integral_congr_unit (fun x hx => h x hx 0 hzero),
    integral_congr_unit (fun y hy => h 0 hzero y hy),
    integral_congr_unit (fun x hx => integral_congr_unit (h x hx))]

private theorem integral_squared_error (a : ℝ) :
    (∫ x in 0..1, (x - a) ^ 2) = 1 / 3 - a + a ^ 2 := by
  calc
    _ = ∫ x in 0..1, (x ^ 2 - (2 * a) * x) + a ^ 2 := by
      congr 1
      funext x
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, integral_pow, integral_id,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

/-- Integrating the two errors for any constant output gives the sum of the
coordinate variances and squared deviations from the common mean. -/
theorem constant_loss (a b : ℝ) :
    pairExpectation (1 / 2) (fun x y => (x - a) ^ 2 + (y - b) ^ 2) =
      2 * variance (1 / 2) + (a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2 := by
  have ha : Continuous (fun x : ℝ => (x - a) ^ 2) := by fun_prop
  have hb : Continuous (fun y : ℝ => (y - b) ^ 2) := by fun_prop
  have hi (x : ℝ) : (∫ y in (0 : ℝ)..1, (x - a) ^ 2 + (y - b) ^ 2) =
      (x - a) ^ 2 + (1 / 3 - b + b ^ 2) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
      (hb.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_squared_error]
    simp
  simp only [pairExpectation, hi]
  rw [intervalIntegral.integral_add (ha.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_add (ha.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)]
  simp only [integral_squared_error, intervalIntegral.integral_const, sub_zero, one_smul]
  unfold variance
  ring

private def preactivationUpper (p : Parameters) : ℝ :=
  relu (p 0) + relu (p 1) + p 2

private theorem preactivationUpper_continuous : Continuous preactivationUpper := by
  unfold preactivationUpper relu
  fun_prop

private theorem mul_le_relu (a x : ℝ) (hx : x ∈ Icc 0 1) : a * x ≤ relu a := by
  rcases le_or_gt 0 a with ha | ha
  · simpa [relu, max_eq_right ha] using mul_le_mul_of_nonneg_left hx.2 ha
  · simpa [relu, max_eq_left ha.le] using mul_nonpos_of_nonpos_of_nonneg ha.le hx.1

private theorem hidden_eq_zero {p : Parameters} (hp : preactivationUpper p < 0)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : hidden p x y = 0 := by
  have h := add_le_add_right (add_le_add (mul_le_relu (p 0) x hx) (mul_le_relu (p 1) y hy)) (p 2)
  exact max_eq_left (h.trans hp.le)

private theorem dead_hidden_loss {p : Parameters} (hp : preactivationUpper p < 0) :
    populationLoss (1 / 2) p =
      2 * variance (1 / 2) + (relu (p 5) - 1 / 4) ^ 2 + (relu (p 6) - 1 / 4) ^ 2 := by
  rw [populationLoss, ← constant_loss (relu (p 5)) (relu (p 6))]
  apply pairExpectation_congr_unit
  intro x hx y hy
  simp [squaredError, reconstruct, hidden_eq_zero hp hx hy]

private theorem dead_hidden_local_min {p : Parameters} (hp : preactivationUpper p < 0)
    (h₁ : relu (p 5) = 1 / 4) (h₂ : relu (p 6) = 1 / 4) :
    IsLocalMin (populationLoss (1 / 2)) p := by
  have hopen : IsOpen {q : Parameters | preactivationUpper q < 0} :=
    isOpen_lt preactivationUpper_continuous continuous_const
  have hp' : {q : Parameters | preactivationUpper q < 0} ∈ 𝓝 p := hopen.mem_nhds hp
  refine Filter.Eventually.mono hp' (fun q hq => ?_)
  rw [dead_hidden_loss hp, dead_hidden_loss hq, h₁, h₂]
  nlinarith [sq_nonneg (relu (q 5) - 1 / 4), sq_nonneg (relu (q 6) - 1 / 4)]

private theorem witness_minimum (a : ℝ) (ha : a ∈ Icc 0 1) :
    IsLocalMin (populationLoss (1 / 2)) (witness a) ∧
    populationLoss (1 / 2) (witness a) = 5 / 24 := by
  have hu : preactivationUpper (witness a) < 0 := by
    change relu 1 + relu a + (-3) < 0
    simp only [relu, max_eq_right zero_le_one, max_eq_right ha.1]
    linarith [ha.2]
  have hb : relu (1 / 4) = 1 / 4 := by norm_num [relu, max_def]
  have hb₁ : relu (witness a 5) = 1 / 4 := hb
  have hb₂ : relu (witness a 6) = 1 / 4 := hb
  refine ⟨dead_hidden_local_min hu hb₁ hb₂, ?_⟩
  rw [dead_hidden_loss hu, hb₁, hb₂]
  norm_num [variance]

/-- The printed O48(2) witnesses, with equal exact population losses.
The ambient domain of each local minimum is all of the seven-dimensional
parameter space. -/
theorem o48_part2_witnesses :
    IsLocalMin (populationLoss (1 / 2)) alignedWitness ∧
    IsLocalMin (populationLoss (1 / 2)) mixedWitness ∧
    monosemanticity alignedWitness = 1 ∧
    monosemanticity mixedWitness = 1 / 2 ∧
    populationLoss (1 / 2) alignedWitness = 5 / 24 ∧
    populationLoss (1 / 2) mixedWitness = 5 / 24 := by
  obtain ⟨ha, hLa⟩ := witness_minimum 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hb, hLb⟩ := witness_minimum 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨ha, hb, ?_, ?_, hLa, hLb⟩
  · norm_num [monosemanticity, alignedWitness, witness, max_def]
  · norm_num [monosemanticity, mixedWitness, witness, max_def]

/-- O48(2) gives two distinct unconstrained local minima at (m,k,S) = (2,1,1/2),
with alignments one and at most one half, and loss gap less than v(S)/10. -/
theorem o48_part2 :
    ∃ p q : Parameters, p ≠ q ∧
      IsLocalMin (populationLoss (1 / 2)) p ∧ IsLocalMin (populationLoss (1 / 2)) q ∧
      monosemanticity p = 1 ∧ monosemanticity q ≤ 1 / 2 ∧
      |populationLoss (1 / 2) p - populationLoss (1 / 2) q| < variance (1 / 2) / 10 := by
  obtain ⟨ha, hb, hMa, hMb, hLa, hLb⟩ := o48_part2_witnesses
  refine ⟨alignedWitness, mixedWitness, ?_, ha, hb, hMa, hMb.le, ?_⟩
  · intro h
    rw [h, hMb] at hMa
    norm_num at hMa
  · rw [hLa, hLb]
    norm_num [variance]

#print axioms constant_loss
#print axioms o48_part2_witnesses
#print axioms o48_part2

end

end MAIS.Alignment
