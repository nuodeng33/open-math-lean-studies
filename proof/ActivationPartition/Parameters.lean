module

public import ActivationPartition.Main

@[expose] public section
namespace MultiplicationBudget.ActivationPartition
open Finset ActivationGrowth ActivationGeometry ActivationBudget
noncomputable section

lemma logTwo_le_half {n : ℝ} (hn : 16 ≤ n) : logTwo n ≤ n/2 := by
  have hn0 : 0 < n := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (x:=n/16) (by positivity)
  have h₄ : Real.log (16:ℝ) = 4*Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
  have hlog : Real.log n = Real.log 16 + Real.log (n/16) := by
    rw [← Real.log_mul (by norm_num) (by positivity : n/16 ≠ 0)]
    congr 1
    ring
  have h₂ : Real.log n ≤ n/4 := by
    rw [hlog,h₄]
    linarith [log_two_bounds.2]
  have hd : 0 < Real.log 2 := by linarith [log_two_bounds.1]
  unfold logTwo
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_nonneg hn0.le (show 0 ≤ Real.log 2 - 1/2 by linarith [log_two_bounds.1])]

lemma ceil_block_bound {p t : ℝ} (ht : 0 < t) (hpt : t ≤ p) :
    (⌈p/t⌉₊:ℝ) ≤ 2*p/t := by
  have hp : 0 ≤ p := ht.le.trans hpt
  have ha := Nat.ceil_lt_add_one (div_nonneg hp ht.le)
  have h₁ : 1 ≤ p/t := (le_div_iff₀ ht).mpr (by simpa using hpt)
  calc
    _ ≤ p/t + 1 := ha.le
    _ ≤ _ := by rw [show 2*p/t = 2*(p/t) by ring]; linarith

/-- Substitute the original n,t,K and rounded block size, with only the
previous probability bound (5) and exposed block point-count as inputs. -/
theorem original_parameter_price (g j : ℕ) (G : ℕ → Finset ℕ) (L r : ℕ → ℝ) (n M : ℝ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n/2 ≤ ((sourceUnion g G).card:ℝ)) (hM : 0 < M)
    (hbase : 2 ≤ L 0) (hstep : ∀ i, i+1 < g → (3/2:ℝ)*L i ≤ L (i+1))
    (hPi : ∀ i ∈ range g, ((G i).card:ℝ) ≤ 2*L i*(n/logTwo n))
    (hr : ∀ k ∈ occupied (sourceUnion g G) M,
      (65536/(n/logTwo n))*(∑ i ∈ range g, ((sourceBucket (sourceUnion g G) M G i k).card:ℝ)*logTwo (L i)) ≤ r k)
    (hblock : (((sourceUnion g G) \ above (sourceUnion g G) M).card:ℝ) ≤
      2*j*(⌈((sourceUnion g G).card:ℝ)/logTwo n⌉₊:ℝ)) :
    (2:ℝ)^28*sizePrice r (occupied (sourceUnion g G) M) length ≤
      (2:ℝ)^(29+32*j-target (sourceUnion g G) (logTwo n)) := by
  have hn0 : 0 < n := by linarith
  have ht : 0 < logTwo n := by
    have h := logTwo_ge_one (by linarith : 2 ≤ n)
    linarith
  have hp : 0 < ((sourceUnion g G).card:ℝ) := by linarith
  have hkt : (n/logTwo n)*logTwo n ≤ 2*(sourceUnion g G).card := by
    rw [div_mul_cancel₀ n ht.ne']
    linarith
  have ha := ceil_block_bound ht ((logTwo_le_half hn).trans hP)
  exact source_target_price g j G L r (n/logTwo n) (logTwo n) M
    (⌈((sourceUnion g G).card:ℝ)/logTwo n⌉₊:ℝ) hdis (div_pos hn0 ht) ht hp hM hkt
    hbase hstep hPi hr hblock ha

end
end MultiplicationBudget.ActivationPartition
