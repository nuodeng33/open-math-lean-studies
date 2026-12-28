module

public import WideWeightedActivation.Bound
public import ActivationPartition.Parameters

@[expose] public section
namespace MultiplicationBudget.WideWeightedActivation
open Finset ActivationBudget ActivationPartition
noncomputable section

/-- Unnormalized weight of a point in the actual source mixture λ. -/
def sourceWeight (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ i ∈ range g, if z ∈ G i then logTwo (L i) else 0

def normalizer (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range g, ((G i).card:ℝ)*logTwo (L i)

def lambdaWeight (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (z : ℕ) : ℝ :=
  sourceWeight g G L z / normalizer g G L

def q1 (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (K : ℝ) : ℕ :=
  ⌈(2:ℝ)^64*normalizer g G L/K⌉₊

lemma sourceWeight_sum (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (S : Finset ℕ) :
    ∑ z ∈ S, sourceWeight g G L z =
      ∑ i ∈ range g, ((G i ∩ S).card:ℝ)*logTwo (L i) := by
  unfold sourceWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : S.filter (fun z => z ∈ G i) = G i ∩ S := by
    ext z
    simp [and_comm]
  rw [he]

lemma sourceWeight_nonneg (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ)
    (hL : ∀ i ∈ range g, 2 ≤ L i) (z : ℕ) :
    0 ≤ sourceWeight g G L z := by
  unfold sourceWeight
  exact sum_nonneg fun i hi => by
    split
    · linarith [logTwo_ge_one (hL i hi)]
    · exact le_rfl

lemma normalizer_positive (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ)
    (hd : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hP : 0 < ((sourceUnion g G).card:ℝ)) (hL : ∀ i ∈ range g, 2 ≤ L i) :
    0 < normalizer g G L := by
  have hc : ((sourceUnion g G).card:ℝ) = ∑ i ∈ range g, ((G i).card:ℝ) := by
    exact_mod_cast source_count g G hd
  have h : (∑ i ∈ range g, ((G i).card:ℝ)) ≤ normalizer g G L := by
    unfold normalizer
    exact sum_le_sum fun i hi => by
      simpa using mul_le_mul_of_nonneg_left (logTwo_ge_one (hL i hi)) (Nat.cast_nonneg ((G i).card))
  exact hP.trans_le (hc.le.trans h)

lemma lambda_nonneg (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ)
    (hB : 0 < normalizer g G L) (hL : ∀ i ∈ range g, 2 ≤ L i) (z : ℕ) :
    0 ≤ lambdaWeight g G L z := div_nonneg (sourceWeight_nonneg g G L hL z) hB.le

lemma lambda_sum (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ)
    (hB : 0 < normalizer g G L) :
    ∑ z ∈ sourceUnion g G, lambdaWeight g G L z = 1 := by
  unfold lambdaWeight
  rw [← sum_div,sourceWeight_sum]
  have he : (∑ i ∈ range g, ((G i ∩ sourceUnion g G).card:ℝ)*logTwo (L i)) = normalizer g G L := by
    unfold normalizer
    apply sum_congr rfl
    intro i hi
    have hs : G i ⊆ sourceUnion g G := fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩
    rw [inter_eq_left.mpr hs]
  rw [he,div_self hB.ne']

lemma lambda_bucket_mass (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (M : ℝ) (k : ℕ) :
    ∑ z ∈ bucket (sourceUnion g G) M (dyadicIndex M) k, lambdaWeight g G L z =
      (∑ i ∈ range g, ((sourceBucket (sourceUnion g G) M G i k).card:ℝ)*logTwo (L i)) /
        normalizer g G L := by
  unfold lambdaWeight
  rw [← sum_div,sourceWeight_sum]
  rfl

/-- Exact original rate (5), from the actual source-weighted probability,
constant c_*, and rounded q1. -/
theorem original_rate (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (K M : ℝ) (k : ℕ)
    (hK : 0 < K) (hB : 0 < normalizer g G L) (hL : ∀ i ∈ range g, 2 ≤ L i) :
    (65536/K)*(∑ i ∈ range g, ((sourceBucket (sourceUnion g G) M G i k).card:ℝ)*logTwo (L i)) ≤
      rate (lambdaWeight g G L) (bucket (sourceUnion g G) M (dyadicIndex M)) (q1 g G L K) k := by
  let N := normalizer g G L
  let A := ∑ i ∈ range g, ((sourceBucket (sourceUnion g G) M G i k).card:ℝ)*logTwo (L i)
  have hA : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _)
    (by linarith [logTwo_ge_one (hL i hi)])
  have hq : (2:ℝ)^64*N/K ≤ (q1 g G L K:ℝ) := Nat.le_ceil _
  have hrate : ((2:ℝ)^48)⁻¹*((2:ℝ)^64*N/K) ≤ cStar*(q1 g G L K:ℝ) :=
    mul_le_mul cStar_lower hq (by positivity) cStar_nonneg
  unfold rate
  rw [lambda_bucket_mass]
  change (65536/K)*A ≤ cStar*(q1 g G L K:ℝ)*(A/N)
  calc
    _ = (((2:ℝ)^48)⁻¹*((2:ℝ)^64*N/K))*(A/N) := by
      have hN : N ≠ 0 := hB.ne'
      field_simp [hN,hK.ne']
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrate (div_nonneg hA hB.le)

end
end MultiplicationBudget.WideWeightedActivation
