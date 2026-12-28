module
public import RollingFourier.PreparationTrace
public import RollingFourier.Terminal

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory Set OriginalOuter OriginalIndex WeightedSinc DiscreteFourier ActivationBudget ActivationPartition
noncomputable section

theorem preparation_fourier_endpoint {G : ℕ→Finset ℕ} {d : ℕ→ℕ} {g : ℕ} {p : Law}
    (trace : PreparationTrace (originalMixtures G) d g p) (h : ℕ) (a : ℤ)
    (L : ℕ→ℝ) (n : ℝ)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16≤n) (hP : n/2≤((sourceUnionOne g G).card:ℝ))
    (hpos : ∀ z∈sourceUnionOne g G, 0<z)
    (hbase : 2≤L g)
    (hscale : ∀ i, 1 ≤ i → i < g → (3/2:ℝ)*L (i+1) ≤ L i)
    (hsize : ∀ i∈indices g, L i*(n/logTwo n)/2≤((G i).card:ℝ) ∧
       ((G i).card:ℝ)≤2*L i*(n/logTwo n))
    (hh : ∀ i∈indices g, (2:ℝ)^71*L i*logTwo (L i)≤((2*h*2^(d i):ℕ):ℝ))
    (hG : ∀ i∈indices g, 0<(G i).card) :
    OriginalOuter.atom (sampleWeight p.w (2*h)) (samples p.x (2*h)) a ≤
      trace.tree.price h*((2:ℝ)^62*(logTwo n/(sourceUnionOne g G).card)*
        (2:ℝ)^(-target (sourceUnionOne g G) (logTwo n))+trace.tree.error h) := by
  have hstart : jointIntegral (p.repeat h) Law.one = ∫ t in Icc (0:ℝ) 1, ‖p.phi t‖^(2*h) := by
    rw [joint_repeat]
    simp [Law.phi_one]
  have hsrc : jointIntegral (trace.tree.folded h) Law.one =
      ∫ t in Icc (0:ℝ) 1, sharedProductOne g G (fun i => ((2*h*2^(d i):ℕ):ℝ)) t := by
    simp only [jointIntegral,Law.phi_one,norm_one,one_pow,mul_one,preparation_original_source trace h _ hG]
  have H := weighted_fourier_one g G L (fun i=>((2*h*2^(d i):ℕ):ℝ)) n hd hn hP hpos hbase hscale hsize hh
  rw [← hsrc] at H
  calc
    _ ≤ jointIntegral (p.repeat h) Law.one := by rw [hstart]; exact weighted_convolution_bound p.w p.x (2*h) a
    _ ≤ _ := (trace.tree.expand h Law.one).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left H _) (zero_le_one.trans (trace.tree.one_le_price h)))
end
end MultiplicationBudget.RollingFourier
