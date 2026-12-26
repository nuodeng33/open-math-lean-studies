module

public import WeightedSinc.Sampling
public import WideWeightedActivation.Main

@[expose] public section
namespace MultiplicationBudget.WeightedSinc
open Finset MeasureTheory ActivationBudget ActivationPartition WideWeightedActivation
noncomputable section

lemma points_fourier (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    fourier (fun z : P => w z) (fun z : P => ((z:ℕ):ℤ)) t = phi P w t := by
  unfold fourier phi DiscreteFourier.tone
  push_cast
  exact sum_coe_sort P (fun z : ℕ => (w z:ℂ)*FrequencyPacking.phase (t*z))

/-- Probability of the actual real-log-weighted q1 sample sum in an
arbitrary real interval of length M. -/
def lambdaInterval (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (K c M : ℝ) : ℝ :=
  let P := sourceUnion g G
  let q := q1 g G L K
  intervalMass (sampleWeight (fun z : P => lambdaWeight g G L z) q)
    (DiscreteFourier.samples (fun z : P => ((z:ℕ):ℤ)) q) c M

lemma lambda_interval_bound (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (K c M : ℝ)
    (hM : 0 < M) (hB : 0 < normalizer g G L)
    (hL : ∀ i ∈ range g, 2 ≤ L i) :
    lambdaInterval g G L K c M ≤
      16*M*(∫ t in FrequencyPacking.band M,
        ‖phi (sourceUnion g G) (lambdaWeight g G L) t‖^(q1 g G L K)) := by
  unfold lambdaInterval
  have h := sample_interval (fun z : sourceUnion g G => lambdaWeight g G L z)
    (fun z : sourceUnion g G => ((z:ℕ):ℤ)) (q1 g G L K) c M
    (fun z => lambda_nonneg g G L hB hL z) hM
  simpa only [points_fourier] using h

/-- Original claim (4), conditional only on the earlier exposed-block point
count and original source-size assumptions. The exact probability is the
finite real-weighted product law, not a surrogate uniform law. -/
theorem original_interval_probability (g j : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (n c M : ℝ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n/2 ≤ ((sourceUnion g G).card:ℝ)) (hM : 0 < M)
    (hbase : 2 ≤ L 0) (hstep : ∀ i, i+1 < g → (3/2:ℝ)*L i ≤ L (i+1))
    (hPi : ∀ i ∈ range g, ((G i).card:ℝ) ≤ 2*L i*(n/logTwo n))
    (hblock : (((sourceUnion g G) \ above (sourceUnion g G) M).card:ℝ) ≤
      2*j*(⌈((sourceUnion g G).card:ℝ)/logTwo n⌉₊:ℝ)) :
    lambdaInterval g G L (n/logTwo n) c M ≤
      (2:ℝ)^(29+32*j-target (sourceUnion g G) (logTwo n)) := by
  have hL : ∀ i ∈ range g, 2 ≤ L i := by
    intro i hi
    have h := source_lower L g hbase hstep i (mem_range.mp hi)
    have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ (3/2)) (n:=i)
    linarith
  have hp : 0 < ((sourceUnion g G).card:ℝ) := by linarith
  have hB := normalizer_positive g G L hdis hp hL
  exact (lambda_interval_bound g G L (n/logTwo n) c M hM hB hL).trans
    (original_fourier_integral g j G L n M hdis hn hP hM hbase hstep hPi hblock)

end
end MultiplicationBudget.WeightedSinc
