module

public import ActivationBudget.Target

@[expose] public section
namespace MultiplicationBudget.ActivationBudget
open Finset ActivationGrowth ActivationGeometry
noncomputable section

/-- The actual point subset target from the source paper bounds the price
appearing in (6). This still assumes the previous rate bound (5), partition
data, and exposed-small-block count. It does not assert the Fourier integral. -/
theorem section4_target_price (P U : Finset ℕ) (g j : ℕ) (L Pi r : ℕ → ℝ)
    (m : ℕ → ℕ → ℝ) (idx : ℕ → ℕ) (K t M a : ℝ)
    (hK : 0 < K) (ht : 0 < t) (hP : 0 < (P.card:ℝ)) (hM : 0 < M)
    (hPK : K*t ≤ 2*P.card)
    (hbase : 2 ≤ L 0) (hstep : ∀ i, i+1 < g → (3/2:ℝ)*L i ≤ L (i+1))
    (hPi : ∀ i ∈ range g, Pi i ≤ 2*L i*K)
    (hm : ∀ i ∈ range g, ∀ k ∈ U, 0 ≤ m i k)
    (hmB : ∀ k ∈ U, ∑ i ∈ range g, m i k = (bucket P M idx k).card)
    (hMass : ∀ i ∈ range g, ∑ k ∈ U, m i k ≤ Pi i)
    (hr : ∀ k ∈ U, (65536/K)*(∑ i ∈ range g, m i k*logTwo (L i)) ≤ r k)
    (hblock : ((P \ above P M).card:ℝ) ≤ 2*j*a)
    (ha : a ≤ 2*P.card/t)
    (hb : ∀ z ∈ above P M, idx z ∈ U ∧
      (2:ℝ)^(idx z)*M ≤ z ∧ (z:ℝ) < (2:ℝ)^(idx z+1)*M) :
    (2:ℝ)^28*sizePrice r U length ≤ (2:ℝ)^(29+32*j-target P t) := by
  let B : ℕ → ℝ := fun k => (bucket P M idx k).card
  let H := thick U B P.card t
  let R := realRemote U H
  have hp := section4_budget U g L Pi B r m K P.card t hK hP ht hPK hbase hstep
    hPi hm hmB hMass hr
  have hT := target_bound P U H M t a idx j hM ht hP hblock ha hb
  change sizePrice r U length ≤ (2:ℝ)^(1-length H-8*(∑ k ∈ R, t*B k/P.card)) at hp
  change target P t ≤ length H+8*(∑ k ∈ R, t*B k/P.card)+32*j at hT
  calc
    _ ≤ (2:ℝ)^28*(2:ℝ)^(1-length H-8*(∑ k ∈ R,t*B k/P.card)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (2:ℝ)^((28:ℝ)+1-length H-8*(∑ k ∈ R,t*B k/P.card)) := by
      rw [← Real.rpow_natCast 2 28,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end
end MultiplicationBudget.ActivationBudget
