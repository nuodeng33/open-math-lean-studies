module

public import WideWeightedActivation.SourceRate

@[expose] public section
namespace MultiplicationBudget.WideWeightedActivation
open Finset MeasureTheory ActivationBudget ActivationPartition ActivationGeometry ActivationGrowth
noncomputable section

/-- The weighted characteristic-function integral in the actual original §3–4.
All angular, source-mixture, rate, bucket, length and target links are proved;
the earlier exposed-block point count is explicit. The preceding squared-sinc
probability-to-integral bound, and the outer sample argument, are separate. -/
theorem original_fourier_integral (g j : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (n M : ℝ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n/2 ≤ ((sourceUnion g G).card:ℝ)) (hM : 0 < M)
    (hbase : 2 ≤ L 0) (hstep : ∀ i, i+1 < g → (3/2:ℝ)*L i ≤ L (i+1))
    (hPi : ∀ i ∈ range g, ((G i).card:ℝ) ≤ 2*L i*(n/logTwo n))
    (hblock : (((sourceUnion g G) \ above (sourceUnion g G) M).card:ℝ) ≤
      2*j*(⌈((sourceUnion g G).card:ℝ)/logTwo n⌉₊:ℝ)) :
    16*M*(∫ x in FrequencyPacking.band M,
      ‖phi (sourceUnion g G) (lambdaWeight g G L) x‖^(q1 g G L (n/logTwo n))) ≤
      (2:ℝ)^(29+32*j-target (sourceUnion g G) (logTwo n)) := by
  let P := sourceUnion g G
  let U := occupied P M
  let w := lambdaWeight g G L
  let B := bucket P M (dyadicIndex M)
  let q := q1 g G L (n/logTwo n)
  let r := rate w B q
  have hn0 : 0 < n := by linarith
  have ht : 0 < logTwo n := by linarith [logTwo_ge_one (by linarith : 2 ≤ n)]
  have hK : 0 < n/logTwo n := div_pos hn0 ht
  have hp : 0 < (P.card:ℝ) := by change 0 < ((sourceUnion g G).card:ℝ); linarith
  have hL : ∀ i ∈ range g, 2 ≤ L i := by
    intro i hi
    have h := source_lower L g hbase hstep i (mem_range.mp hi)
    have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ (3/2)) (n:=i)
    linarith
  have hN := normalizer_positive g G L hdis hp hL
  have hw : ∀ z ∈ P, 0 ≤ w z := fun z _ => lambda_nonneg g G L hN hL z
  have hm : ∑ z ∈ P, w z = 1 := lambda_sum g G L hN
  have hB : ∀ k ∈ U, B k ⊆ P := fun k _ z hz => (mem_filter.mp (mem_filter.mp hz).1).1
  have hD : (↑U : Set ℕ).PairwiseDisjoint B := bucket_disjoint P M
  have ok : FrequencyPacking.Aligned M w B U := by
    intro k hk z hz
    obtain ⟨hpz,hab,hlo,hhi⟩ := (bucket_iff P M hM z k).mp hz
    exact ⟨hlo,hhi,hw z hpz⟩
  have hr : ∀ k ∈ U, (65536/(n/logTwo n))*(∑ i ∈ range g,
      ((sourceBucket P M G i k).card:ℝ)*logTwo (L i)) ≤ r k :=
    fun k _ => original_rate g G L (n/logTwo n) M k hK hN hL
  have h₁ := scaled_integral_bound P U w B q M hM ok hw hm hB hD
  have h₂ := original_parameter_price g j G L r n M hdis hn hP hM hbase hstep hPi hr hblock
  exact h₁.trans h₂

end
end MultiplicationBudget.WideWeightedActivation
