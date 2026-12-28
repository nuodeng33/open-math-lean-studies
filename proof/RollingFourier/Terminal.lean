module
public import RollingFourier.Iteration
public import OriginalIndex.Main

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory Set OriginalOuter OriginalIndex WeightedSinc DiscreteFourier
open ActivationBudget ActivationPartition
noncomputable section
variable {A : Type} [Fintype A]

/-- Deterministic endpoint of the §5 backward integral chain. Inputs
htrace and hsource must be established for the actual retained lists
by the sampling construction; this is not a replacement for that
construction or for the R,J cost estimates. The source endpoint uses
the original WEIGHTED-FOURIER (1), with its original eight hypotheses. -/
theorem rolling_fourier_endpoint (w : A → ℝ) (x : A → ℤ) (H : ℕ) (a : ℤ)
    (g : ℕ) (G : ℕ → Finset ℕ) (L h : ℕ → ℝ) (n : ℝ)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n/2 ≤ ((sourceUnionOne g G).card:ℝ))
    (hpos : ∀ z ∈ sourceUnionOne g G, 0 < z)
    (hbase : 2 ≤ L g)
    (hscale : ∀ i, 1 ≤ i → i < g → (3/2:ℝ)*L (i+1) ≤ L i)
    (hsize : ∀ i ∈ indices g, L i*(n/logTwo n)/2 ≤ ((G i).card:ℝ) ∧
      ((G i).card:ℝ) ≤ 2*L i*(n/logTwo n))
    (hh : ∀ i ∈ indices g, (2:ℝ)^71*L i*logTwo (L i) ≤ h i)
    (I c e : ℕ → ℝ) (m : ℕ) (loss : ℝ)
    (hc : ∀ j, 1 ≤ c j) (he : ∀ j, 0 ≤ e j)
    (htrace : ∀ j, I j ≤ c j * (I (j+1)+e j))
    (hstart : I 0 = ∫ t in Icc (0:ℝ) 1, ‖WeightedSinc.fourier w x t‖^H)
    (hsource : I m = ∫ t in Icc (0:ℝ) 1, sharedProductOne g G h t)
    (herr : ∑ j ∈ range m, e j ≤ loss) :
    OriginalOuter.atom (sampleWeight w H) (samples x H) a ≤
      (∏ j ∈ range m, c j) *
      ((2:ℝ)^62*(logTwo n/(sourceUnionOne g G).card)*
      (2:ℝ)^(-target (sourceUnionOne g G) (logTwo n)) + loss) := by
  have hnon : 0 ≤ ∏ j ∈ range m, c j := prod_nonneg fun _ _ => zero_le_one.trans (hc _)
  have hsrc := weighted_fourier_one g G L h n hd hn hP hpos hbase hscale hsize hh
  rw [← hsource] at hsrc
  calc
    _ ≤ I 0 := by rw [hstart]; exact weighted_convolution_bound w x H a
    _ ≤ _ := (backward_cost I c e m hc he htrace).trans
      (mul_le_mul_of_nonneg_left (add_le_add hsrc herr) hnon)

end
end MultiplicationBudget.RollingFourier
