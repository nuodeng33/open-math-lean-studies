module

public import ActivationPartition.Sources

@[expose] public section
namespace MultiplicationBudget.ActivationPartition
open Finset ActivationGrowth ActivationGeometry ActivationBudget
noncomputable section

/-- A concrete disjoint source family supplies all masses and the exact
partition. Only earlier (5), source size growth, and exposed block facts are
assumed; the previous abstract dyadic and source-count assumptions are gone. -/
theorem source_target_price (g j : ℕ) (G : ℕ → Finset ℕ) (L r : ℕ → ℝ)
    (K t M a : ℝ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hK : 0 < K) (ht : 0 < t) (hP : 0 < ((sourceUnion g G).card:ℝ)) (hM : 0 < M)
    (hPK : K*t ≤ 2*(sourceUnion g G).card)
    (hbase : 2 ≤ L 0) (hstep : ∀ i, i+1 < g → (3/2:ℝ)*L i ≤ L (i+1))
    (hPi : ∀ i ∈ range g, ((G i).card:ℝ) ≤ 2*L i*K)
    (hr : ∀ k ∈ occupied (sourceUnion g G) M,
      (65536/K)*(∑ i ∈ range g, ((sourceBucket (sourceUnion g G) M G i k).card:ℝ)*logTwo (L i)) ≤ r k)
    (hblock : (((sourceUnion g G) \ above (sourceUnion g G) M).card:ℝ) ≤ 2*j*a)
    (ha : a ≤ 2*(sourceUnion g G).card/t) :
    (2:ℝ)^28*sizePrice r (occupied (sourceUnion g G) M) length ≤
      (2:ℝ)^(29+32*j-target (sourceUnion g G) t) := by
  let P := sourceUnion g G
  let U := occupied P M
  let m : ℕ → ℕ → ℝ := fun i k => (sourceBucket P M G i k).card
  apply section4_target_price P U g j L (fun i => (G i).card) r m (dyadicIndex M) K t M a
    hK ht hP hM hPK hbase hstep hPi
  · intro i hi k hk
    exact Nat.cast_nonneg _
  · intro k hk
    change ∑ i ∈ range g, ((sourceBucket P M G i k).card:ℝ) = (bucket P M (dyadicIndex M) k).card
    exact_mod_cast bucket_mass_sum g G M hdis k
  · intro i hi
    change ∑ k ∈ occupied P M, ((sourceBucket P M G i k).card:ℝ) ≤ (G i).card
    exact_mod_cast source_mass_bound P M G i
  · exact hr
  · exact hblock
  · exact ha
  · exact occupied_bounds P M hM

end
end MultiplicationBudget.ActivationPartition
