module
public import RollingFourier.EndToEnd

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter OriginalIndex WeightedSinc DiscreteFourier ActivationBudget ActivationPartition CutRanks Variations Specialization ProjectiveSections LocalFlags
open scoped NNReal
noncomputable section

/-- Exact original H-fold convolution endpoint on the already constructed
tagged trace. No SECOND-TERM budget inequality or modified target is used.
The rejection sum is charged to actual R supplied by the trace constructor. -/
theorem trace_original_H
    {G : ℕ → Finset ℕ} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (trace : PreparationTrace (originalMixtures G) d g p)
    (L : ℕ → ℝ) (n_real K_real R_actual : ℝ)
    (hg : 1 ≤ g) (hn : 256 ≤ n_real) (hK : 1 ≤ K_real)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hP : n_real / 2 ≤ ((sourceUnionOne g G).card : ℝ))
    (hpos : ∀ z ∈ sourceUnionOne g G, 0 < z)
    (hL_ge : ∀ i ∈ Icc 1 g, (2 : ℝ)^20 ≤ L i)
    (hscale : ∀ i, 1 ≤ i → i < g → (3/2:ℝ)*L (i+1) ≤ L i)
    (hsize : ∀ i ∈ indices g, L i * (n_real / logTwo n_real) / 2 ≤ ((G i).card : ℝ) ∧
      ((G i).card : ℝ) ≤ 2 * L i * (n_real / logTwo n_real))
    (hh : ∀ i ∈ indices g, (2 : ℝ)^71 * L i * logTwo (L i) ≤ ((2^16*2^d i : ℕ):ℝ))
    (hd_upper : ∀ i ∈ Icc 1 g, ((2 ^ 16 * 2 ^ d i : ℕ) : ℝ) ≤ (2 : ℝ) ^ 72 * L i * (Real.log (L i) / Real.log 2))
    (hG : ∀ i ∈ indices g, 0 < (G i).card)
    (hL1 : L 1 ≤ n_real)
    (hd_log : ∀ i ∈ Icc 1 g, (d i : ℝ) ≤ 3 * (Real.log (L i) / Real.log 2))
    (R_row : Fin (trace.taggedRows (2 ^ 15)).length → ℝ)
    (hR_actual_nn : 0 ≤ R_actual)
    (hR_row_nn : ∀ idx, 0 ≤ R_row idx)
    (hR_sum_le_actual : (∑ idx, R_row idx) / K_real ^ 2 ≤ R_actual)
    (heps : ∀ idx : Fin (trace.taggedRows (2 ^ 15)).length,
      let tr := (trace.taggedRows (2 ^ 15))[idx.val]
      let w := canonWold K_real L d tr.prep tr.level
      tr.data.eps ≤
        102400 * ((tr.level : ℝ)^2 * K_real /
          (thetaLevel K_real (L tr.prep) w tr.level * L tr.prep * w)) *
          (R_row idx / K_real ^ 2) +
          386 * (1 / (L tr.prep)^2 + n_real ^ (-1/10:ℝ)))
    (hrel : ∀ tr ∈ trace.taggedRows (2 ^ 15), tr.data.rel = n_real ^ (-1/5:ℝ))
    (herr : ∀ tr ∈ trace.taggedRows (2 ^ 15), tr.data.err ≤ 2 * n_real ^ (-12:ℝ)) :
    let η := canonCExp * (1 / (Real.log (L g) / Real.log 2)^3 +
         (Real.log (L g) / Real.log 2)/L g +
         L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1/10:ℝ))
    ∀ a : ℤ,
      OriginalOuter.atom (sampleWeight p.w (2^16)) (samples p.x (2^16)) a ≤
        (2:ℝ)^(η*(R_actual+1)) *
        ((2:ℝ)^62 * (logTwo n_real/(sourceUnionOne g G).card) *
        (2:ℝ)^(-target (sourceUnionOne g G) (logTwo n_real)) + n_real^(-8:ℝ)) := by
  have hL_pos : ∀ i ∈ Icc 1 g, 0 < L i := fun i hi =>
    (by positivity : (0:ℝ) < (2:ℝ)^20).trans_le (hL_ge i hi)
  have hbase : (2:ℝ)^20 ≤ L g := hL_ge g (mem_Icc.2 ⟨hg,le_rfl⟩)
  let trows := trace.taggedRows (2 ^ 15)
  let Wold_row : Fin trows.length → ℝ := fun idx =>
    canonWold K_real L d trows[idx.val].prep trows[idx.val].level
  have hWold_pos_all : ∀ p ∈ Icc 1 g, ∀ j, 0 < canonWold K_real L d p j := by
    intro p hp j
    unfold canonWold
    by_cases hj1 : j ≤ 1
    · simp only [hj1, ↓reduceIte]; have := hL_pos p hp; positivity
    · simp only [hj1, ↓reduceIte]
      by_cases hjd : j ≤ d p
      · simp only [hjd, ↓reduceIte]
        unfold poolSize; have := hL_pos p hp
        exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < K_real * (L p) ^ (1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))))
      · simp only [hjd, ↓reduceIte]
        by_cases hp1 : p ≤ 1
        · simp only [hp1, ↓reduceIte]
          unfold poolSize; have := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
          exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < K_real * (L 1) ^ (1 / (32 * Real.sqrt ((d 1 : ℕ) : ℝ))))
        · simp only [hp1, ↓reduceIte]
          apply lt_min
          · unfold poolSize; have := hL_pos p hp
            exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < K_real * (L p) ^ (1 / (32 * Real.sqrt ((d p : ℕ) : ℝ))))
          · unfold poolSize
            have hp_prev : p - 1 ∈ Icc 1 g := mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hp).2; omega⟩
            have := hL_pos (p - 1) hp_prev
            exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < K_real * (L (p - 1)) ^ (1 / (32 * Real.sqrt ((if p = 2 then d 1 else d (p - 1) + 1 : ℕ) : ℝ))))
  have hWold_row_pos : ∀ idx : Fin trows.length, 0 < Wold_row idx := by
    intro idx
    have hmem := List.getElem_mem idx.isLt
    have hprop := trace.tagged_exponent (2 ^ 15) trows[idx.val] hmem
    exact hWold_pos_all trows[idx.val].prep (mem_Icc.2 ⟨hprop.1, hprop.2.1⟩) trows[idx.val].level
  have hge_exp := global_exponent_from_tagged_charges trace L n_real K_real 102400 386
    Wold_row R_row hg hn hK (by norm_num) (by norm_num) hL_ge hscale hd_upper
    hWold_row_pos hR_row_nn heps
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u_g := Real.log (L g) / Real.log 2
  let u_1 := Real.log (L 1) / Real.log 2
  let E_rate := 1 / u_g ^ 3 + u_g / L g + L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)
  let η := canonCExp * E_rate
  have hug_pos : 0 < u_g := div_pos (Real.log_pos (by linarith [hbase])) hlog2
  have hu1_pos : 0 < u_1 := div_pos (Real.log_pos (by linarith [hL_ge 1 (mem_Icc.2 ⟨le_rfl, hg⟩)])) hlog2
  have hE_nn : 0 ≤ E_rate := by
    have h1 := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
    have h3 := hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩)
    have h5 : 0 < n_real := by linarith
    have _ := hu1_pos
    dsimp only [E_rate]; positivity
  have hη_nn : 0 ≤ η := mul_nonneg canonCExp_pos.le hE_nn
  have herr_tree : ∀ row ∈ trace.tree.rows (2 ^ 15), row.err ≤ 2 * n_real ^ (-12 : ℝ) := by
    intro row hrow
    rw [← trace.tagged_rows (2 ^ 15), List.mem_map] at hrow
    obtain ⟨tr, htr, rfl⟩ := hrow
    exact herr tr htr
  -- Combine eps sum + rel sum ≤ η * (R_actual + 1) * Real.log 2
  have hglobal_exp :
      (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).eps) +
      (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) ≤
      η * (R_actual + 1) * Real.log 2 := by
    have heps_fin : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).eps) =
        ((trace.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum :=
      (list_sum_rows (trace.tree.rows (2 ^ 15)) (fun r => (r.exponent : ℝ) * r.eps)).symm
    have heps_le : ((trace.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum ≤
        (absCExp 102400 386 / (16 * Real.log 2)) * (E_rate * (R_actual + 1)) := by
      have hdiv : ((trace.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum ≤
          (absCExp 102400 386 / (16 * Real.log 2)) *
            ((1 / u_g ^ 3) * ((∑ idx, R_row idx) / K_real ^ 2) + u_g / L g + L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      refine hdiv.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by have := absCExp_pos 102400 386 (by norm_num); positivity)
      have h1 : (1 / u_g ^ 3) * ((∑ idx, R_row idx) / K_real ^ 2) ≤ (1 / u_g ^ 3) * R_actual :=
        mul_le_mul_of_nonneg_left hR_sum_le_actual (by positivity)
      have h2 : 0 ≤ u_g / L g + L 1 * u_1 * n_real ^ (-1 / 10 : ℝ) := by
        have := hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩)
        have := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
        have : 0 < n_real := by linarith
        positivity
      have h3 : 0 ≤ 1 / u_g ^ 3 := by positivity
      dsimp only [E_rate]
      nlinarith
    have hrel_le : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) ≤
        (6 * (2 : ℝ) ^ 74) * (E_rate * (R_actual + 1)) := by
      have hrel_eq : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
          (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
            ((trace.tree.rows (2 ^ 15))[i.val]).rel) =
          ∑ idx : Fin trows.length, (trows[idx.val].data.exponent : ℝ) * trows[idx.val].data.rel := by
        rw [← list_sum_rows (trace.tree.rows (2 ^ 15)) (fun r => (r.exponent : ℝ) * r.rel),
          ← trace.tagged_rows (2 ^ 15), List.map_map]
        exact list_sum_rows trows (fun tr => (tr.data.exponent : ℝ) * tr.data.rel)
      rw [hrel_eq]
      have h1 : (∑ idx : Fin trows.length, (trows[idx.val].data.exponent : ℝ) * trows[idx.val].data.rel) ≤
          ∑ idx : Fin trows.length,
            (trows[idx.val].data.exponent : ℝ) * (1 / (L trows[idx.val].prep) ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
        apply sum_le_sum; intro idx _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [hrel trows[idx.val] (List.getElem_mem idx.isLt)]
        have hrp : n_real ^ (-1 / 5 : ℝ) ≤ n_real ^ (-1 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hpos_L : 0 ≤ 1 / (L trows[idx.val].prep) ^ 2 := by positivity
        linarith
      have h2 := tagged_rows_err_sum trace L n_real hg (by linarith) hL_ge hscale hd_upper
      have hsqrt23 : Real.sqrt (2 / 3 : ℝ) ≤ 5 / 6 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hden_inv : 1 / (1 - Real.sqrt (2 / 3 : ℝ)) ≤ 6 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hug_Lg_nn : 0 ≤ u_g / L g := div_nonneg hug_pos.le (hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩)).le
      have hL1_nn : 0 ≤ L 1 * u_1 * n_real ^ (-1 / 10 : ℝ) := by
        have := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
        have : 0 < n_real := by linarith
        positivity
      have h3 : (u_g / L g) / (1 - Real.sqrt (2 / 3 : ℝ)) ≤ 6 * (u_g / L g) := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hden_inv hug_Lg_nn
      have h4 : (2 : ℝ) ^ 74 * ((u_g / L g) / (1 - Real.sqrt (2 / 3 : ℝ)) + 3 * L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) ≤
          (6 * (2 : ℝ) ^ 74) * E_rate := by
        have : 0 ≤ 1 / u_g ^ 3 := by positivity
        dsimp only [E_rate]; nlinarith
      have h5 : (6 * (2 : ℝ) ^ 74) * E_rate ≤ (6 * (2 : ℝ) ^ 74) * (E_rate * (R_actual + 1)) := by
        nlinarith
      exact h1.trans (h2.trans (h4.trans h5))
    rw [heps_fin]
    have hsum := add_le_add heps_le hrel_le
    have hrew : (absCExp 102400 386 / (16 * Real.log 2)) * (E_rate * (R_actual + 1)) +
        (6 * (2 : ℝ) ^ 74) * (E_rate * (R_actual + 1)) = η * (R_actual + 1) * Real.log 2 := by
      dsimp only [η, canonCExp]
      field_simp [hlog2.ne']
    exact hsum.trans hrew.le
  -- Row count bound ≤ n_real ^ 4 / 2
  have hcount_tr : ((trace.tree.rows (2 ^ 15)).length : ℝ) ≤ n_real ^ 4 / 2 := by
    rw [trace.rows_length (2 ^ 15)]
    exact row_count_le_n4 L d g n_real hg hn
      (fun i hi => (by norm_num : (2 : ℝ) ≤ 2 ^ 20).trans (hL_ge i hi)) hL1 hscale hd_log
  exact rolling_fourier_H_convolution trace L n_real hd (by linarith) hP hpos
    (by linarith [show (2:ℝ) ≤ (2:ℝ)^20 by norm_num]) hscale hsize hh hG
    R_actual η hR_actual_nn hη_nn hcount_tr herr_tree hglobal_exp
#print axioms trace_original_H
end
end MultiplicationBudget.RollingFourier
