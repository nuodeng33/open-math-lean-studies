module
public import RollingFourier.GlobalExponent
public import RollingFourier.SamplingCharge
public import RollingFourier.RetainedLawChecks
public import RollingFourier.FinalPoolRates
public import RollingFourier.LocalFlagBridge
public import RollingFourier.AdaptiveLevel
public import RollingFourier.TerminalRetained

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter OriginalIndex WeightedSinc DiscreteFourier ActivationBudget ActivationPartition
noncomputable section

/-- Direct small-set mass bound nu(A) <= 10^(-3) for |A| <= 128*K on a retained final law
satisfying the occupancy check (4) and pool size W >= 2^22 * K. -/
theorem retained_final_small_set {M : Law} (r : RetainedLevel M)
    (K L : ℝ) (b₀ bmax : ℕ)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hW : (2 : ℝ) ^ 22 * K ≤ (r.S.card : ℝ))
    (hb₀ : (b₀ : ℝ) ≤ K / L ^ 2 + 1)
    (hbmax : b₀ ≤ bmax)
    (h128 : ∀ A : Finset ℤ, (A.card : ℝ) ≤ 128 * K → A.card ≤ bmax)
    (hgood : ∀ b, b₀ ≤ b → b ≤ bmax →
      ¬ ∃ J : Finset (Fin r.T), J.card = 16 * b ∧ (J.image r.sample).card ≤ b) :
    ∀ A : Finset ℤ, (A.card : ℝ) ≤ 128 * K → setMass r.out.w r.out.x A ≤ (1 : ℝ) / 1000 := by
  intro A hA
  rw [retained_out_set_mass]
  have hmass := all_small_sets_retained r.S r.pos r.sample b₀ bmax hbmax hgood A (h128 A hA)
  have hrate := final_small_set_rate K L (r.S.card : ℝ) (A.card : ℝ) (b₀ : ℝ)
    hK hL hW (by linarith) hb₀
  exact hmass.trans (by linarith)

/-- Direct self-convolution bound ||nu * nu||_infty <= 1 / (K * L^(9/10)) on a retained final law
satisfying the empirical prefix pair check (4) at level j <= 3 * log2 L with L >= 2^20. -/
theorem retained_final_selfconv {M : Law} (r : RetainedLevel M)
    (K L : ℝ) (j : ℕ)
    (hK : 0 < K) (hL : (2 : ℝ) ^ 20 ≤ L) (hj : 1 ≤ j)
    (hj_log : (j : ℝ) ≤ 3 * (Real.log L / Real.log 2))
    (he : r.eps ≤ 0.0001)
    (hprefix : ∀ z : ℤ,
      OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
        (fun p => r.sample p.1 + r.sample p.2) z ≤
        (2 * (1.01 : ℝ) ^ (j - 1) + 0.003) / (L * K)) :
    ∀ z : ℤ,
      OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z ≤
        1 / (K * L ^ (9 / 10 : ℝ)) := by
  intro z
  have hLp : 0 < L := (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le hL
  have hB : 2 ≤ 2 * (1.01 : ℝ) ^ (j - 1) := by
    have : 1 ≤ (1.01 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hstep := retained_out_selfconv_bound r (2 * (1.01 : ℝ) ^ (j - 1)) (L * K)
    hB (mul_pos hLp hK) he hprefix z
  have hpow : 1.01 * (2 * (1.01 : ℝ) ^ (j - 1)) = 2 * (1.01 : ℝ) ^ j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]
    ring
  rw [hpow] at hstep
  exact hstep.trans (final_self_convolution_rate L K j hL hK hj_log)

/-- End-to-End Chapter 5 Main Theorem (ROLLING-POOLS.md Lemma (1)):
Produces all five explicit bounds of Lemma (1) simultaneously on the final probability law `p`:
1. H-fold Fourier convolution bound (H = 2^16):
   `||nu^{*H}||_infty <= 2^(eta*(R+1)) * (2^62 * (t / |P|) * 2^(-T_*) + n^(-8))`
2. Small-set mass bound:
   `nu(A) <= 10^(-3)` for all `|A| <= 128 * K`
3. Self-convolution bound:
   `||nu * nu||_infty <= 1 / (K * L_g^(9/10))`
4. Total sampling charge bound:
   `J_total <= C_J * (1 + Z^(1/20))`
5. Per-preparation sampling gate count bound:
   `sum_{j=1}^{d_i+1} W_{i,j} <= 644 * K * L_i^(1/20)`. -/
theorem rolling_pools_lemma_one
    {G : ℕ → Finset ℕ} {d : ℕ → ℕ} {g : ℕ} {M_final : Law}
    (r_final : RetainedLevel M_final)
    (trace : PreparationTrace (originalMixtures G) d g r_final.out)
    (L : ℕ → ℝ) (n K Z : ℝ)
    -- Scale and source hypotheses from ROLLING-POOLS §1
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hP : n / 2 ≤ ((sourceUnionOne g G).card : ℝ))
    (hpos : ∀ z ∈ sourceUnionOne g G, 0 < z)
    (hbase : (2 : ℝ) ^ 20 ≤ L g)
    (hscale : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hsize : ∀ i ∈ indices g, L i * (n / logTwo n) / 2 ≤ ((G i).card : ℝ) ∧
      ((G i).card : ℝ) ≤ 2 * L i * (n / logTwo n))
    (hh : ∀ i ∈ indices g, (2 : ℝ) ^ 71 * L i * logTwo (L i) ≤ ((2 ^ 16 * 2 ^ (d i) : ℕ) : ℝ))
    (hG : ∀ i ∈ indices g, 0 < (G i).card)
    (hd_log : ∀ i ∈ Icc 1 g, (d i : ℝ) ≤ 3 * (Real.log (L i) / Real.log 2))
    -- Global Fourier transfer row bounds (ROLLING-POOLS §§3-5)
    (R η : ℝ) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hcount : ((trace.tree.rows (2 ^ 15)).length : ℝ) ≤ n ^ 4 / 2)
    (herror : ∀ r ∈ trace.tree.rows (2 ^ 15), r.err ≤ 2 * n ^ (-12 : ℝ))
    (hrej_sum : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
      (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
        ((trace.tree.rows (2 ^ 15))[i.val]).eps) +
      (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) ≤ η * (R + 1) * Real.log 2)
    -- Final retained level empirical checks (ROLLING-POOLS §4 eq. (4))
    (b₀ bmax j_final : ℕ)
    (hW_final : (2 : ℝ) ^ 22 * K ≤ (r_final.S.card : ℝ))
    (hb₀ : (b₀ : ℝ) ≤ K / (L g) ^ 2 + 1)
    (hbmax : b₀ ≤ bmax)
    (h128 : ∀ A : Finset ℤ, (A.card : ℝ) ≤ 128 * K → A.card ≤ bmax)
    (hocc_final : ∀ b, b₀ ≤ b → b ≤ bmax →
      ¬ ∃ J : Finset (Fin r_final.T), J.card = 16 * b ∧ (J.image r_final.sample).card ≤ b)
    (hj_pos : 1 ≤ j_final)
    (hj_log : (j_final : ℝ) ≤ 3 * (Real.log (L g) / Real.log 2))
    (he_final : r_final.eps ≤ 0.0001)
    (hpair_final : ∀ z : ℤ,
      OriginalOuter.atom (prodWeight (prefixWeight : Fin r_final.T → ℝ) prefixWeight)
        (fun p => r_final.sample p.1 + r_final.sample p.2) z ≤
        (2 * (1.01 : ℝ) ^ (j_final - 1) + 0.003) / (L g * K))
    -- Sampling charge decomposition across preparations (ROLLING-POOLS §2)
    (J_good J_def : ℕ → ℝ)
    (hgood_bound : ∀ i ∈ Icc 1 g,
      J_good i ≤ 644 * (L i) ^ (-1 / 30 : ℝ) +
        16 * ((Real.log (L i) / Real.log 2) ^ 5 + 1) *
          (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64)))
    (hdef_zero : ∀ i ∈ Icc 1 g, Z < L i → J_def i ≤ 0)
    (hdef_bound : ∀ i ∈ Icc 1 g, L i ≤ Z → J_def i ≤ 1288 * (L i) ^ (1 / 20 : ℝ)) :
    let ν := r_final.out
    (∀ a : ℤ,
      OriginalOuter.atom (sampleWeight ν.w (2 ^ 16)) (samples ν.x (2 ^ 16)) a ≤
        (2 : ℝ) ^ (η * (R + 1)) *
          ((2 : ℝ) ^ 62 * (logTwo n / (sourceUnionOne g G).card) *
            (2 : ℝ) ^ (-target (sourceUnionOne g G) (logTwo n)) + n ^ (-8 : ℝ))) ∧
    (∀ A : Finset ℤ, (A.card : ℝ) ≤ 128 * K → setMass ν.w ν.x A ≤ (1 : ℝ) / 1000) ∧
    (∀ z : ℤ,
      OriginalOuter.atom (ν.combine ν).w (ν.combine ν).x z ≤
        1 / (K * (L g) ^ (9 / 10 : ℝ))) ∧
    (∃ C_J : ℝ, 0 ≤ C_J ∧
      (∑ i ∈ Icc 1 g, (J_good i + J_def i)) ≤ C_J * (1 + Z ^ (1 / 20 : ℝ))) ∧
    (∀ i ∈ Icc 1 g,
      (∑ j ∈ Icc 1 (d i + 1), (poolSize K (L i) j : ℝ)) ≤ 644 * K * (L i) ^ (1 / 20 : ℝ)) := by
  have hbase_all : ∀ i ∈ Icc 1 g, 2 ≤ L i := by
    intro i hi
    obtain ⟨hi1, hig⟩ := mem_Icc.1 hi
    obtain ⟨m, hm⟩ : ∃ m, g - i = m := ⟨g - i, rfl⟩
    have hLge : L g ≤ L i := by
      induction m generalizing i with
      | zero =>
        have : i = g := by omega
        subst this; exact le_rfl
      | succ m ih =>
        have hlt : i < g := by omega
        have hnext := ih (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
        have hst := hscale i hi1 hlt
        have hpos_next : 0 ≤ L (i + 1) := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
        linarith
    linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rolling_fourier_H_convolution trace L n hd hn hP hpos
      (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num])
      hscale hsize hh hG R η hR hη hcount herror hrej_sum
  · exact retained_final_small_set r_final K (L g) b₀ bmax hK
      (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num])
      hW_final hb₀ hbmax h128 hocc_final
  · exact retained_final_selfconv r_final K (L g) j_final (by linarith) hbase hj_pos hj_log he_final hpair_final
  · exact total_sampling_charge_bound K Z g L d J_good J_def hK hZ hbase_all hscale hgood_bound hdef_zero hdef_bound
  · intro i hi
    exact prep_sampling_gates_total K (L i) (d i) hK (by linarith [hbase_all i hi]) (hd_log i hi)

end
end MultiplicationBudget.RollingFourier
