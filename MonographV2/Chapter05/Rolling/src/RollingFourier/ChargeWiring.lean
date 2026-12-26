module
public import RollingFourier.SamplingCharge
public import RollingFourier.GlobalExponent
public import RollingFourier.GlobalRollingCost
public import RollingFourier.RollingRows
public import RollingFourier.ChargeSums

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset OriginalIndex
noncomputable section

lemma RollingTree.rows_eps_nonneg {p : Law} (tree : RollingTree p) (h : ℕ) :
    ∀ r ∈ tree.rows h, 0 ≤ r.eps := by
  induction tree generalizing h with
  | leaf _ => simp [RollingTree.rows]
  | sum _ next ih =>
    intro r hr
    simp only [RollingTree.rows, List.mem_cons] at hr
    rcases hr with rfl | hr
    · unfold RetainedLevel.row RetainedLevel.eps; positivity
    · exact ih (2 * h) r hr
  | merge _ _ next ihl ihr =>
    intro r hr
    simp only [RollingTree.rows, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr | hr
    · unfold RetainedLevel.row RetainedLevel.eps; positivity
    · exact ihl h r hr
    · exact ihr h r hr

/-- Helper: sum of `h * (1 / L^2 + n^(-1/10))` over all tagged rows of a `PreparationTrace`
is bounded by `C_err_sum * (u_g / L_g + L_1 * u_1 * n^(-1/10))`. -/
lemma tagged_rows_err_sum {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (trace : PreparationTrace P d g p) (L : ℕ → ℝ) (n_real : ℝ)
    (hg : 1 ≤ g) (hn : 1 ≤ n_real)
    (hL_ge : ∀ i ∈ Icc 1 g, (2 : ℝ) ^ 20 ≤ L i)
    (hstep : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hd_ub : ∀ i ∈ Icc 1 g, ((2 ^ 16 * 2 ^ d i : ℕ) : ℝ) ≤ (2 : ℝ) ^ 72 * L i * (Real.log (L i) / Real.log 2)) :
    let trows := trace.taggedRows (2 ^ 15)
    let u_g := Real.log (L g) / Real.log 2
    let u_1 := Real.log (L 1) / Real.log 2
    (∑ idx : Fin trows.length,
      (trows[idx.val].data.exponent : ℝ) * (1 / (L trows[idx.val].prep) ^ 2 + n_real ^ (-1 / 10 : ℝ))) ≤
      (2 : ℝ) ^ 74 * ((u_g / L g) / (1 - Real.sqrt (2 / 3)) + 3 * L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) := by
  intro trows u_g u_1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : 0 < n_real := lt_of_lt_of_le zero_lt_one hn
  have hL_pos : ∀ i ∈ Icc 1 g, 0 < L i := fun i hi =>
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le (hL_ge i hi)
  -- Convert Fin sum to List.sum over trows
  have hfin_eq : (∑ idx : Fin trows.length,
      (trows[idx.val].data.exponent : ℝ) * (1 / (L trows[idx.val].prep) ^ 2 + n_real ^ (-1 / 10 : ℝ))) =
      (trows.map (fun tr => (tr.data.exponent : ℝ) * (1 / (L tr.prep) ^ 2 + n_real ^ (-1 / 10 : ℝ)))).sum :=
    (list_sum_rows trows (fun tr => (tr.data.exponent : ℝ) * (1 / (L tr.prep) ^ 2 + n_real ^ (-1 / 10 : ℝ)))).symm
  rw [hfin_eq]
  -- Induction on trace to collapse the list sum into ∑ i ∈ Icc 1 g, (2 * 2^15 * 2^(d i)) * (1/(L i)^2 + n^(-1/10))
  have hlist_le : ∀ {k : ℕ} {q : Law} (tr : PreparationTrace P d k q),
      (∀ i ∈ Icc 1 k, 0 < L i) →
      ((tr.taggedRows (2 ^ 15)).map
        (fun z => (z.data.exponent : ℝ) * (1 / (L z.prep) ^ 2 + n_real ^ (-1 / 10 : ℝ)))).sum ≤
        ∑ i ∈ Icc 1 k, (2 : ℝ) * ((2 ^ 16 * 2 ^ d i : ℕ) : ℝ) * (1 / (L i) ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
    intro k q tr
    induction tr with
    | first cur =>
      intro hLk
      have hfactor : (((cur.taggedRows (2 ^ 15)).map (fun z => (⟨1, z.1, z.2⟩ : TaggedRow))).map
          (fun z => (z.data.exponent : ℝ) * (1 / (L z.prep) ^ 2 + n_real ^ (-1 / 10 : ℝ)))).sum =
          ((cur.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ))).sum *
            (1 / (L 1) ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
        rw [List.map_map, ← cur.tagged_rows (2 ^ 15), List.map_map]
        have hmul : ∀ (l : List (ℕ × PriceRow)) (c : ℝ),
            (l.map (fun z => (z.2.exponent : ℝ) * c)).sum = (l.map (fun z => (z.2.exponent : ℝ))).sum * c := by
          intro l c; induction l with
          | nil => simp
          | cons a t ih => simp [ih, add_mul]
        exact hmul (cur.taggedRows (2 ^ 15)) (1 / (L 1) ^ 2 + n_real ^ (-1 / 10 : ℝ))
      simp only [PreparationTrace.taggedRows]
      rw [hfactor, cur.exponent_sum (2 ^ 15)]
      simp only [Icc_self, sum_singleton]
      have hfac_nn : 0 ≤ 1 / (L 1) ^ 2 + n_real ^ (-1 / 10 : ℝ) :=
        add_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)
      apply mul_le_mul_of_nonneg_right _ hfac_nn
      push_cast
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (d 1) := by positivity
      linarith [show (2 * ((2 ^ 15 : ℕ) : ℝ)) * ((2 : ℝ) ^ (d 1) - 1) =
        (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (d 1) - (2 : ℝ) ^ (16 : ℕ) by norm_num; ring,
        show (2 : ℝ) * ((2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (d 1)) =
          2 * (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (d 1) by ring]
    | @next k' old cur prev now merge ih =>
      intro hLk
      have hLk' : ∀ i ∈ Icc 1 k', 0 < L i := fun i hi =>
        hLk i (mem_Icc.2 ⟨(mem_Icc.1 hi).1, (mem_Icc.1 hi).2.trans (Nat.le_succ k')⟩)
      simp only [PreparationTrace.taggedRows, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      have hnow_sum : (((now.taggedRows (2 ^ 15)).map (fun z => (⟨k' + 1, z.1, z.2⟩ : TaggedRow))).map
          (fun z => (z.data.exponent : ℝ) * (1 / (L z.prep) ^ 2 + n_real ^ (-1 / 10 : ℝ)))).sum =
          ((now.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ))).sum *
            (1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
        rw [List.map_map, ← now.tagged_rows (2 ^ 15), List.map_map]
        have hmul : ∀ (l : List (ℕ × PriceRow)) (c : ℝ),
            (l.map (fun z => (z.2.exponent : ℝ) * c)).sum = (l.map (fun z => (z.2.exponent : ℝ))).sum * c := by
          intro l c; induction l with
          | nil => simp
          | cons a t ih => simp [ih, add_mul]
        exact hmul (now.taggedRows (2 ^ 15)) (1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ))
      rw [hnow_sum, now.exponent_sum (2 ^ 15)]
      have hIcc : Icc 1 (k' + 1) = insert (k' + 1) (Icc 1 k') := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hih := ih hLk'
      have hmerge_exp : ((merge.row (2 ^ 15)).exponent : ℝ) = ((2 ^ 16 : ℕ) : ℝ) := by
        simp [RetainedLevel.row]
      rw [hmerge_exp]
      have hfac_nn : 0 ≤ 1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ) :=
        add_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)
      have hcoeff : ((2 ^ 16 : ℕ) : ℝ) + 2 * ((2 ^ 15 : ℕ) : ℝ) * ((2 : ℝ) ^ d (k' + 1) - 1) ≤
          2 * ((2 ^ 16 * 2 ^ d (k' + 1) : ℕ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (2 : ℝ) ^ d (k' + 1) := one_le_pow₀ (by norm_num)
        nlinarith [show ((2 ^ 15 : ℕ) : ℝ) = (2 : ℝ) ^ 15 by norm_num,
          show ((2 ^ 16 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ 15 by norm_num]
      have hhead : ((2 ^ 16 : ℕ) : ℝ) * (1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ)) +
          2 * ((2 ^ 15 : ℕ) : ℝ) * ((2 : ℝ) ^ d (k' + 1) - 1) * (1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ)) ≤
          2 * ((2 ^ 16 * 2 ^ d (k' + 1) : ℕ) : ℝ) * (1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
        have hrew : ((2 ^ 16 : ℕ) : ℝ) * (1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ)) +
            2 * ((2 ^ 15 : ℕ) : ℝ) * ((2 : ℝ) ^ d (k' + 1) - 1) * (1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ)) =
            (((2 ^ 16 : ℕ) : ℝ) + 2 * ((2 ^ 15 : ℕ) : ℝ) * ((2 : ℝ) ^ d (k' + 1) - 1)) *
              (1 / (L (k' + 1)) ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hcoeff hfac_nn
      linarith
  refine (hlist_le trace hL_pos).trans ?_
  -- Apply hd_ub to each term
  have hstep1 : (∑ i ∈ Icc 1 g, (2 : ℝ) * ((2 ^ 16 * 2 ^ d i : ℕ) : ℝ) * (1 / (L i) ^ 2 + n_real ^ (-1 / 10 : ℝ))) ≤
      (2 : ℝ) ^ 73 * (∑ i ∈ Icc 1 g, (Real.log (L i) / Real.log 2) / L i) +
      (2 : ℝ) ^ 73 * n_real ^ (-1 / 10 : ℝ) * (∑ i ∈ Icc 1 g, L i * (Real.log (L i) / Real.log 2)) := by
    have hsum_split :
        (∑ i ∈ Icc 1 g, (2 : ℝ) * ((2 ^ 16 * 2 ^ d i : ℕ) : ℝ) * (1 / (L i) ^ 2 + n_real ^ (-1 / 10 : ℝ))) ≤
        ∑ i ∈ Icc 1 g, ((2 : ℝ) ^ 73 * ((Real.log (L i) / Real.log 2) / L i) +
          (2 : ℝ) ^ 73 * n_real ^ (-1 / 10 : ℝ) * (L i * (Real.log (L i) / Real.log 2))) := by
      apply sum_le_sum
      intro i hi
      have hLip := hL_pos i hi
      have hub := hd_ub i hi
      have hfac_nn : 0 ≤ 1 / (L i) ^ 2 + n_real ^ (-1 / 10 : ℝ) :=
        add_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub (by norm_num : (0 : ℝ) ≤ 2)) hfac_nn
      have hrew : 2 * ((2 : ℝ) ^ 72 * L i * (Real.log (L i) / Real.log 2)) * (1 / (L i) ^ 2 + n_real ^ (-1 / 10 : ℝ)) =
          (2 : ℝ) ^ 73 * ((Real.log (L i) / Real.log 2) / L i) +
          (2 : ℝ) ^ 73 * n_real ^ (-1 / 10 : ℝ) * (L i * (Real.log (L i) / Real.log 2)) := by
        field_simp [hLip.ne']
      linarith
    refine hsum_split.trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine hstep1.trans ?_
  have hlog_ge2 : ∀ i ∈ Icc 1 g, 2 ≤ Real.log (L i) := by
    intro i hi
    have h1 := Real.log_le_log (by positivity) (hL_ge i hi)
    rw [Real.log_pow] at h1; push_cast at h1
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    linarith
  have hL_ge2 : ∀ i ∈ Icc 1 g, 2 ≤ L i := fun i hi => (by norm_num : (2 : ℝ) ≤ 2 ^ 20).trans (hL_ge i hi)
  have hrev := reverse_logarithmic_residual_sum L g hg hL_pos hlog_ge2 hstep
  have hfwd := forward_scale_log_sum L g hg hL_ge2 hstep
  have h1 : (2 : ℝ) ^ 73 * (∑ i ∈ Icc 1 g, (Real.log (L i) / Real.log 2) / L i) ≤
      (2 : ℝ) ^ 74 * ((u_g / L g) / (1 - Real.sqrt (2 / 3))) := by
    have hden_pos : 0 < 1 - Real.sqrt (2 / 3 : ℝ) := by
      have : Real.sqrt (2 / 3 : ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hug_nn : 0 ≤ u_g / L g := div_nonneg (div_nonneg (Real.log_nonneg (by linarith [hL_ge2 g (mem_Icc.2 ⟨hg, le_rfl⟩)])) hlog2.le) (hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩)).le
    have hterm_nn : 0 ≤ (u_g / L g) / (1 - Real.sqrt (2 / 3)) := div_nonneg hug_nn hden_pos.le
    have hmul := mul_le_mul_of_nonneg_left hrev (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 73)
    linarith [show (2 : ℝ) ^ 73 * ((u_g / L g) / (1 - Real.sqrt (2 / 3))) ≤
      (2 : ℝ) ^ 74 * ((u_g / L g) / (1 - Real.sqrt (2 / 3))) by nlinarith [hterm_nn]]
  have h2 : (2 : ℝ) ^ 73 * n_real ^ (-1 / 10 : ℝ) * (∑ i ∈ Icc 1 g, L i * (Real.log (L i) / Real.log 2)) ≤
      (2 : ℝ) ^ 74 * (3 * L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) := by
    have hL1p := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
    have hu1_nn : 0 ≤ u_1 := div_nonneg (Real.log_nonneg (by linarith [hL_ge2 1 (mem_Icc.2 ⟨le_rfl, hg⟩)])) hlog2.le
    have hnp_nn : 0 ≤ n_real ^ (-1 / 10 : ℝ) := Real.rpow_nonneg hn_pos.le _
    have hmul := mul_le_mul_of_nonneg_left hfwd (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 73) hnp_nn)
    have hterm_nn : 0 ≤ 3 * L 1 * u_1 * n_real ^ (-1 / 10 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL1p.le) hu1_nn) hnp_nn
    linarith [show (2 : ℝ) ^ 73 * n_real ^ (-1 / 10 : ℝ) * (3 * L 1 * u_1) =
      (2 : ℝ) ^ 73 * (3 * L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) by ring,
      show (2 : ℝ) ^ 73 * (3 * L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) ≤
        (2 : ℝ) ^ 74 * (3 * L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) by nlinarith [hterm_nn]]
  linarith

/-- Per-preparation non-deficient actual sampling charge bound (weakened to `≤` on `S.card`). -/
theorem prep_nondeficient_charge_bound (K L : ℝ) (d : ℕ)
    (Wold : ℕ → ℝ) (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hK : 1 ≤ K) (hL : 2 ≤ L) (hd : (d : ℝ) ≤ 3 * (Real.log L / Real.log 2))
    (hWold1 : Wold 1 = L * K / 2)
    (hWold_ge : ∀ j ∈ Icc 2 (d + 1), (poolSize K L (j - 1) : ℝ) / 2 ≤ Wold j)
    (hScard : ∀ j ∈ Icc 1 (d + 1), (S j).card ≤ poolSize K L j)
    (hnear : ∀ j ∈ Icc 1 (d + 1), ∀ i ∈ S j, 2 - thetaLevel K L (Wold j) j ≤ c j i / K) :
    (∑ j ∈ Icc 1 (d + 1), samplingCharge (S j) (c j) K) ≤
      644 * L ^ (-1 / 30 : ℝ) +
        16 * ((Real.log L / Real.log 2) ^ 5 + 1) *
          (2 : ℝ) ^ (-((Real.log L / Real.log 2) ^ (2 / 5 : ℝ) / 64)) := by
  have hLp : 0 < L := by linarith
  have hKp : 0 < K := by linarith
  have hL1 : 1 ≤ L := by linarith
  let u := Real.log L / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu1 : 1 ≤ u := (one_le_div hlog2).2 (Real.log_le_log (by norm_num) hL)
  have hterm : ∀ j ∈ Icc 1 (d + 1),
      samplingCharge (S j) (c j) K ≤
        2 * L ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
    intro j hj
    have hθnn : 0 ≤ thetaLevel K L (Wold j) j := (thetaLevel_pos K L (Wold j) j hLp).le
    have hsc0 := samplingCharge_near (S j) (c j) K (thetaLevel K L (Wold j) j) hKp hθnn (hnear j hj)
    have hsc : samplingCharge (S j) (c j) K ≤ thetaLevel K L (Wold j) j * (poolSize K L j : ℝ) / K :=
      hsc0.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hScard j hj)) hθnn) hKp.le)
    by_cases hj1 : j = 1
    · subst hj1
      have h1 := nondeficient_level_charge_one K L hK hL
      have hθ1 : thetaLevel K L (Wold 1) 1 =
          max (L ^ (-1 / 12 : ℝ)) (u ^ 4 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (K / (L * K / 2))) := by
        unfold thetaLevel; rw [hWold1]; simp [u]
      have hdiv : thetaLevel K L (Wold 1) 1 * (poolSize K L 1 : ℝ) / K ≤
          2 * L ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * L ^ (-31 / 32 : ℝ) := by
        rw [hθ1, mul_div_assoc]; exact h1
      have hpow_le : L ^ (-31 / 32 : ℝ) ≤ (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
        have hL_eq : L = (2 : ℝ) ^ u := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : Real.log 2 * u = Real.log L := by dsimp only [u]; field_simp [hlog2.ne']
          rw [this, Real.exp_log hLp]
        rw [hL_eq, ← Real.rpow_mul (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hu25 : u ^ (2 / 5 : ℝ) ≤ u := by
          calc
            u ^ (2 / 5 : ℝ) ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
            _ = u := Real.rpow_one u
        linarith
      have hmul_le : 4 * u ^ 4 * L ^ (-31 / 32 : ℝ) ≤
          4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
    · have hj2 : 2 ≤ j := by have := (mem_Icc.1 hj).1; omega
      have h2 := nondeficient_level_charge_ge_two K L (Wold j) j hK hL hj2
        (hWold_ge j (mem_Icc.2 ⟨hj2, (mem_Icc.1 hj).2⟩))
      dsimp only at h2
      rw [mul_div_assoc] at hsc
      exact hsc.trans h2
  have hsum : (∑ j ∈ Icc 1 (d + 1), samplingCharge (S j) (c j) K) ≤
      ((d + 1 : ℕ) : ℝ) * (2 * L ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64))) := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 (d + 1), (2 * L ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64))) :=
          sum_le_sum hterm
      _ = ((Icc 1 (d + 1)).card : ℝ) * _ := by rw [sum_const, nsmul_eq_mul]
      _ = ((d + 1 : ℕ) : ℝ) * _ := by rw [Nat.card_Icc]; simp
  refine hsum.trans ?_
  rw [mul_add]
  apply add_le_add
  · have hd1 : ((d + 1 : ℕ) : ℝ) ≤ 322 * L ^ (3 / 160 : ℝ) := by
      have hlog := log_div_log2_le_rpow L hL1
      have h1 : (1 : ℝ) ≤ L ^ (3 / 160 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      push_cast; linarith
    have hpow : L ^ (3 / 160 : ℝ) * L ^ (-5 / 96 : ℝ) = L ^ (-1 / 30 : ℝ) := by
      rw [← Real.rpow_add hLp]; norm_num
    calc
      ((d + 1 : ℕ) : ℝ) * (2 * L ^ (-5 / 96 : ℝ))
        ≤ (322 * L ^ (3 / 160 : ℝ)) * (2 * L ^ (-5 / 96 : ℝ)) :=
          mul_le_mul_of_nonneg_right hd1 (by positivity)
      _ = 644 * (L ^ (3 / 160 : ℝ) * L ^ (-5 / 96 : ℝ)) := by ring
      _ = 644 * L ^ (-1 / 30 : ℝ) := by rw [hpow]
  · have hd_u : ((d + 1 : ℕ) : ℝ) ≤ 4 * u := by push_cast; linarith
    have hu5 : 4 * u * (4 * u ^ 4) ≤ 16 * (u ^ 5 + 1) := by nlinarith
    calc
      ((d + 1 : ℕ) : ℝ) * (4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)))
        ≤ (4 * u) * (4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64))) :=
          mul_le_mul_of_nonneg_right hd_u (by positivity)
      _ = (4 * u * (4 * u ^ 4)) * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by ring
      _ ≤ 16 * (u ^ 5 + 1) * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) :=
          mul_le_mul_of_nonneg_right hu5 (by positivity)

/-- Per-preparation deficient actual sampling charge bound (weakened to `≤` on `S.card`). -/
theorem prep_deficient_charge_bound (K L : ℝ) (d : ℕ)
    (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hd : (d : ℝ) ≤ 3 * (Real.log L / Real.log 2))
    (hScard : ∀ j ∈ Icc 1 (d + 1), (S j).card ≤ poolSize K L j)
    (hc : ∀ j ∈ Icc 1 (d + 1), ∀ i ∈ S j, 0 ≤ c j i) :
    (∑ j ∈ Icc 1 (d + 1), samplingCharge (S j) (c j) K) ≤ 1288 * L ^ (1 / 20 : ℝ) := by
  have hKp : 0 < K := by linarith
  have hgates := prep_sampling_gates_total K L d hK hL hd
  calc
    (∑ j ∈ Icc 1 (d + 1), samplingCharge (S j) (c j) K)
      ≤ ∑ j ∈ Icc 1 (d + 1), 2 * (poolSize K L j : ℝ) / K := by
        apply sum_le_sum
        intro j hj
        have h := samplingCharge_any (S j) (c j) K hKp (hc j hj)
        exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hScard j hj)) (by norm_num)) hKp.le)
    _ = (2 / K) * ∑ j ∈ Icc 1 (d + 1), (poolSize K L j : ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ ≤ (2 / K) * (644 * K * L ^ (1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgates (by positivity)
    _ = 1288 * L ^ (1 / 20 : ℝ) := by field_simp [hKp.ne']; ring

/-- Total actual sampling charge across all `g` preparations satisfies `≤ C_J * (1 + Z^(1/20))`. -/
theorem actual_total_sampling_charge_bound (K Z : ℝ) (g : ℕ) (L : ℕ → ℝ) (d : ℕ → ℕ)
    (Wold : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ → ℝ)
    (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hbase : ∀ p ∈ Icc 1 g, 2 ≤ L p)
    (hstep : ∀ p, 1 ≤ p → p < g → (3 / 2 : ℝ) * L (p + 1) ≤ L p)
    (hd : ∀ p ∈ Icc 1 g, (d p : ℝ) ≤ 3 * (Real.log (L p) / Real.log 2))
    (hWold1 : ∀ p ∈ Icc 1 g, Wold p 1 = L p * K / 2)
    (hWold_ge : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 2 (d p + 1), (poolSize K (L p) (j - 1) : ℝ) / 2 ≤ Wold p j)
    (hScard : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p + 1), (S p j).card ≤ poolSize K (L p) j)
    (hc_nn : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p + 1), ∀ i ∈ S p j, 0 ≤ c p j i)
    (hnondef : ∀ p ∈ Icc 1 g, Z < L p → ∀ j ∈ Icc 1 (d p + 1), ∀ i ∈ S p j,
      2 - thetaLevel K (L p) (Wold p j) j ≤ c p j i / K) :
    ∃ C_J : ℝ, 0 ≤ C_J ∧
      (∑ p ∈ Icc 1 g, ∑ j ∈ Icc 1 (d p + 1), samplingCharge (S p j) (c p j) K) ≤
        C_J * (1 + Z ^ (1 / 20 : ℝ)) := by
  classical
  let J_good : ℕ → ℝ := fun p =>
    if Z < L p then ∑ j ∈ Icc 1 (d p + 1), samplingCharge (S p j) (c p j) K else 0
  let J_def : ℕ → ℝ := fun p =>
    if L p ≤ Z then ∑ j ∈ Icc 1 (d p + 1), samplingCharge (S p j) (c p j) K else 0
  have hsplit : ∀ p ∈ Icc 1 g,
      (∑ j ∈ Icc 1 (d p + 1), samplingCharge (S p j) (c p j) K) = J_good p + J_def p := by
    intro p _
    dsimp only [J_good, J_def]
    by_cases hlt : Z < L p
    · have hnot : ¬ L p ≤ Z := not_le.2 hlt; simp [hlt, hnot]
    · have hle : L p ≤ Z := not_lt.1 hlt; simp [hlt, hle]
  have hgood_b : ∀ p ∈ Icc 1 g,
      J_good p ≤ 644 * (L p) ^ (-1 / 30 : ℝ) +
        16 * ((Real.log (L p) / Real.log 2) ^ 5 + 1) *
          (2 : ℝ) ^ (-((Real.log (L p) / Real.log 2) ^ (2 / 5 : ℝ) / 64)) := by
    intro p hp
    dsimp only [J_good]
    split_ifs with hlt
    · exact prep_nondeficient_charge_bound K (L p) (d p) (Wold p) (S p) (c p)
        hK (hbase p hp) (hd p hp) (hWold1 p hp) (hWold_ge p hp) (hScard p hp) (hnondef p hp hlt)
    · have hLp : 0 < L p := by linarith [hbase p hp]
      have hu : 0 ≤ Real.log (L p) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith [hbase p hp])) (Real.log_nonneg (by norm_num))
      positivity
  have hdef_z : ∀ p ∈ Icc 1 g, Z < L p → J_def p ≤ 0 := by
    intro p _ hlt; dsimp only [J_def]; simp [not_le.2 hlt]
  have hdef_b : ∀ p ∈ Icc 1 g, L p ≤ Z → J_def p ≤ 1288 * (L p) ^ (1 / 20 : ℝ) := by
    intro p hp hle
    dsimp only [J_def]; simp only [hle, ↓reduceIte]
    exact prep_deficient_charge_bound K (L p) (d p) (S p) (c p)
      hK (by linarith [hbase p hp]) (hd p hp) (hScard p hp) (hc_nn p hp)
  have htot := total_sampling_charge_bound_abs K Z g L d J_good J_def
    hK hZ hbase hstep hgood_b hdef_z hdef_b
  refine ⟨absCJ, absCJ_nonneg, ?_⟩
  rw [sum_congr rfl hsplit]
  exact htot

/-- Direct absolute-constant form of `actual_total_sampling_charge_bound` using the 0-argument
universal constant `absCJ : ℝ` (so `absCJ` cannot depend on any input parameters). -/
theorem actual_total_sampling_charge_bound_abs (K Z : ℝ) (g : ℕ) (L : ℕ → ℝ) (d : ℕ → ℕ)
    (Wold : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ → ℝ)
    (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hbase : ∀ p ∈ Icc 1 g, 2 ≤ L p)
    (hstep : ∀ p, 1 ≤ p → p < g → (3 / 2 : ℝ) * L (p + 1) ≤ L p)
    (hd : ∀ p ∈ Icc 1 g, (d p : ℝ) ≤ 3 * (Real.log (L p) / Real.log 2))
    (hWold1 : ∀ p ∈ Icc 1 g, Wold p 1 = L p * K / 2)
    (hWold_ge : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 2 (d p + 1), (poolSize K (L p) (j - 1) : ℝ) / 2 ≤ Wold p j)
    (hScard : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p + 1), (S p j).card ≤ poolSize K (L p) j)
    (hc_nn : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p + 1), ∀ i ∈ S p j, 0 ≤ c p j i)
    (hnondef : ∀ p ∈ Icc 1 g, Z < L p → ∀ j ∈ Icc 1 (d p + 1), ∀ i ∈ S p j,
      2 - thetaLevel K (L p) (Wold p j) j ≤ c p j i / K) :
    (∑ p ∈ Icc 1 g, ∑ j ∈ Icc 1 (d p + 1), samplingCharge (S p j) (c p j) K) ≤
      absCJ * (1 + Z ^ (1 / 20 : ℝ)) := by
  classical
  let J_good : ℕ → ℝ := fun p =>
    if Z < L p then ∑ j ∈ Icc 1 (d p + 1), samplingCharge (S p j) (c p j) K else 0
  let J_def : ℕ → ℝ := fun p =>
    if L p ≤ Z then ∑ j ∈ Icc 1 (d p + 1), samplingCharge (S p j) (c p j) K else 0
  have hsplit : ∀ p ∈ Icc 1 g,
      (∑ j ∈ Icc 1 (d p + 1), samplingCharge (S p j) (c p j) K) = J_good p + J_def p := by
    intro p _; dsimp only [J_good, J_def]
    by_cases hlt : Z < L p
    · have hnot : ¬ L p ≤ Z := not_le.2 hlt; simp [hlt, hnot]
    · have hle : L p ≤ Z := not_lt.1 hlt; simp [hlt, hle]
  have hgood_b : ∀ p ∈ Icc 1 g,
      J_good p ≤ 644 * (L p) ^ (-1 / 30 : ℝ) +
        16 * ((Real.log (L p) / Real.log 2) ^ 5 + 1) *
          (2 : ℝ) ^ (-((Real.log (L p) / Real.log 2) ^ (2 / 5 : ℝ) / 64)) := by
    intro p hp; dsimp only [J_good]; split_ifs with hlt
    · exact prep_nondeficient_charge_bound K (L p) (d p) (Wold p) (S p) (c p)
        hK (hbase p hp) (hd p hp) (hWold1 p hp) (hWold_ge p hp) (hScard p hp) (hnondef p hp hlt)
    · have hLp : 0 < L p := by linarith [hbase p hp]
      have hu : 0 ≤ Real.log (L p) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith [hbase p hp])) (Real.log_nonneg (by norm_num))
      positivity
  have hdef_z : ∀ p ∈ Icc 1 g, Z < L p → J_def p ≤ 0 := by
    intro p _ hlt; dsimp only [J_def]; simp [not_le.2 hlt]
  have hdef_b : ∀ p ∈ Icc 1 g, L p ≤ Z → J_def p ≤ 1288 * (L p) ^ (1 / 20 : ℝ) := by
    intro p hp hle; dsimp only [J_def]; simp only [hle, ↓reduceIte]
    exact prep_deficient_charge_bound K (L p) (d p) (S p) (c p)
      hK (by linarith [hbase p hp]) (hd p hp) (hScard p hp) (hc_nn p hp)
  rw [sum_congr rfl hsplit]
  exact total_sampling_charge_bound_abs K Z g L d J_good J_def hK hZ hbase hstep hgood_b hdef_z hdef_b

/-- Automatic row-count bound `((∑ i ∈ indices g, d i) + (g - 1) : ℝ) ≤ n_real ^ 4 / 2`. -/
theorem row_count_le_n4 (L : ℕ → ℝ) (d : ℕ → ℕ) (g : ℕ) (n_real : ℝ)
    (hg : 1 ≤ g) (hn : 256 ≤ n_real)
    (hL_ge : ∀ i ∈ Icc 1 g, 2 ≤ L i)
    (hL1 : L 1 ≤ n_real)
    (hstep : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hd : ∀ i ∈ Icc 1 g, (d i : ℝ) ≤ 3 * (Real.log (L i) / Real.log 2)) :
    (((∑ i ∈ indices g, d i) + (g - 1) : ℕ) : ℝ) ≤ n_real ^ 4 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  -- Show (3/2)^(g - 1) * 2 ≤ L 1 ≤ n_real, so g ≤ 3 * n_real (in fact g ≤ n_real)
  have hgeom : ∀ k, k < g → (3 / 2 : ℝ) ^ k * L g ≤ L (g - k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hst := hstep (g - (m + 1)) (by omega) (by omega)
      have heq : g - (m + 1) + 1 = g - m := by omega
      rw [heq] at hst
      calc
        (3 / 2 : ℝ) ^ (m + 1) * L g = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ m * L g) := by ring
        _ ≤ (3 / 2 : ℝ) * L (g - m) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ L (g - (m + 1)) := hst
  have hg_pow : (3 / 2 : ℝ) ^ (g - 1) * 2 ≤ n_real := by
    have h1 := hgeom (g - 1) (by omega)
    have hsub : g - (g - 1) = 1 := by omega
    rw [hsub] at h1
    have hLg := hL_ge g (mem_Icc.2 ⟨hg, le_rfl⟩)
    nlinarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (g - 1) by positivity]
  have hg_le_n : (g : ℝ) ≤ 2 * n_real := by
    have hlin : (1 : ℝ) + ((g - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (g - 1) := by
      have hber := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) (g - 1)
      linarith [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub hg, Nat.cast_one]
    linarith
  have hd_le : ∀ i ∈ indices g, (d i : ℝ) ≤ 6 * n_real := by
    intro i hi
    have hi_icc : i ∈ Icc 1 g := by simpa [indices] using hi
    have hdi := hd i hi_icc
    have hLi_le_L1 : L i ≤ L 1 := by
      have hgen : ∀ m, 1 ≤ m → m ≤ g → L m ≤ L 1 := by
        intro m hm1 hmg
        induction m with
        | zero => omega
        | succ k ihk =>
          by_cases hk : k = 0
          · subst hk; exact le_rfl
          · have hprev := ihk (by omega) (by omega)
            have hst := hstep k (by omega) (by omega)
            have hLp := hL_ge (k + 1) (mem_Icc.2 ⟨by omega, hmg⟩)
            linarith
      exact hgen i (mem_Icc.1 hi_icc).1 (mem_Icc.1 hi_icc).2
    have hlog_le : Real.log (L i) ≤ n_real := by
      have h1 : Real.log (L i) ≤ Real.log n_real := Real.log_le_log (by linarith [hL_ge i hi_icc]) (hLi_le_L1.trans hL1)
      have h2 : Real.log n_real ≤ n_real - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hdiv : Real.log (L i) / Real.log 2 ≤ 2 * n_real := by
      rw [div_le_iff₀ hlog2]
      nlinarith
    linarith
  have hsum_d : ((∑ i ∈ indices g, d i : ℕ) : ℝ) ≤ (g : ℝ) * (6 * n_real) := by
    rw [Nat.cast_sum]
    calc
      (∑ i ∈ indices g, (d i : ℝ)) ≤ ∑ _ ∈ indices g, (6 * n_real) := sum_le_sum hd_le
      _ = ((indices g).card : ℝ) * (6 * n_real) := by rw [sum_const, nsmul_eq_mul]
      _ = (g : ℝ) * (6 * n_real) := by simp [indices]
  have hg1_le : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := Nat.cast_le.2 (Nat.sub_le g 1)
  have hn_sq : 256 * n_real ≤ n_real ^ 2 := by nlinarith
  have hn_4 : (256 * n_real) ^ 2 ≤ (n_real ^ 2) ^ 2 := by nlinarith
  rw [Nat.cast_add, Nat.cast_sum] at *
  nlinarith

/-- Absolute universal exponent-budget constant `absCExp Cp C_err : ℝ`
(independent of all scale, source, and route parameters). -/
def absCExp (Cp C_err : ℝ) : ℝ :=
  let C₁ := Classical.choose rejection_coefficient_bound
  let C₀ := (2 : ℝ) ^ 73 * Cp * C₁
  let C_base := max (C₀ + 1) (C_err * (2 : ℝ) ^ 74 * max (1 / (1 - Real.sqrt (2 / 3))) 3)
  16 * Real.log 2 * C_base

lemma absCExp_pos (Cp C_err : ℝ) (hCp : 0 ≤ Cp) : 0 < absCExp Cp C_err := by
  unfold absCExp
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC1 : 0 ≤ Classical.choose rejection_coefficient_bound :=
    (Classical.choose_spec rejection_coefficient_bound).1
  have hC0 : 0 ≤ (2 : ℝ) ^ 73 * Cp * Classical.choose rejection_coefficient_bound := by positivity
  have hCbase : 0 < max ((2 : ℝ) ^ 73 * Cp * Classical.choose rejection_coefficient_bound + 1)
      (C_err * (2 : ℝ) ^ 74 * max (1 / (1 - Real.sqrt (2 / 3))) 3) :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  positivity

/-- Global exponent budget wired directly from tagged rows of `PreparationTrace`,
combining `uniform_rejection_total` + `tagged_rows_err_sum` into the exact bound required by
`rolling_pools_lemma_one`. -/
theorem global_exponent_from_tagged_charges {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (trace : PreparationTrace P d g p) (L : ℕ → ℝ) (n_real K_real Cp C_err : ℝ)
    (Wold_row R_row : Fin (trace.taggedRows (2 ^ 15)).length → ℝ)
    (hg : 1 ≤ g) (hn : 256 ≤ n_real) (hK : 1 ≤ K_real) (hCp : 0 ≤ Cp) (hCerr : 0 ≤ C_err)
    (hL_ge : ∀ i ∈ Icc 1 g, (2 : ℝ) ^ 20 ≤ L i)
    (hstep : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hd_ub : ∀ i ∈ Icc 1 g, ((2 ^ 16 * 2 ^ d i : ℕ) : ℝ) ≤ (2 : ℝ) ^ 72 * L i * (Real.log (L i) / Real.log 2))
    (hWold_pos : ∀ idx, 0 < Wold_row idx)
    (hR_nn : ∀ idx, 0 ≤ R_row idx)
    (heps_row : ∀ idx : Fin (trace.taggedRows (2 ^ 15)).length,
      let tr := (trace.taggedRows (2 ^ 15))[idx.val]
      tr.data.eps ≤
        Cp * ((tr.level : ℝ) ^ 2 * K_real /
          (thetaLevel K_real (L tr.prep) (Wold_row idx) tr.level * L tr.prep * Wold_row idx)) *
          (R_row idx / K_real ^ 2) +
        C_err * (1 / (L tr.prep) ^ 2 + n_real ^ (-1 / 10 : ℝ))) :
    16 * Real.log 2 * ((trace.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum ≤
      absCExp Cp C_err * ((1 / (Real.log (L g) / Real.log 2) ^ 3) * ((∑ idx, R_row idx) / K_real ^ 2) +
        (Real.log (L g) / Real.log 2) / L g +
        L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ)) := by
  let trows := trace.taggedRows (2 ^ 15)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : ∀ i ∈ Icc 1 g, 0 < L i := fun i hi =>
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le (hL_ge i hi)
  let u_g := Real.log (L g) / Real.log 2
  have hug_pos : 0 < u_g := div_pos (Real.log_pos (by linarith [hL_ge g (mem_Icc.2 ⟨hg, le_rfl⟩)])) hlog2
  -- Define arrays for uniform_rejection_total
  let j_fn : Fin trows.length → ℕ := fun idx => trows[idx.val].level
  let u_fn : Fin trows.length → ℝ := fun idx => Real.log (L trows[idx.val].prep) / Real.log 2
  let K_fn : Fin trows.length → ℝ := fun _ => K_real
  let L_fn : Fin trows.length → ℝ := fun idx => L trows[idx.val].prep
  let θ_fn : Fin trows.length → ℝ := fun idx => thetaLevel K_real (L trows[idx.val].prep) (Wold_row idx) trows[idx.val].level
  let R_fn : Fin trows.length → ℝ := fun idx => R_row idx / K_real ^ 2
  let eps_fn : Fin trows.length → ℝ := fun idx => trows[idx.val].data.eps
  let h_fn : Fin trows.length → ℝ := fun idx => (trows[idx.val].data.exponent : ℝ)
  let err_fn : Fin trows.length → ℝ := fun idx => C_err * (1 / (L trows[idx.val].prep) ^ 2 + n_real ^ (-1 / 10 : ℝ))
  have hL_mono : ∀ i ∈ Icc 1 g, L g ≤ L i := by
    intro i hi
    obtain ⟨m, hm⟩ : ∃ m, g - i = m := ⟨g - i, rfl⟩
    have hgen : ∀ m i, i ∈ Icc 1 g → g - i = m → L g ≤ L i := by
      intro m; induction m with
      | zero => intro i hi hm; have : i = g := by have := mem_Icc.1 hi; omega
                subst this; exact le_rfl
      | succ k ihk =>
        intro i hi hk
        have hprev := ihk (i + 1) (mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hi).2; omega⟩) (by omega)
        have hst := hstep i (mem_Icc.1 hi).1 (by have := (mem_Icc.1 hi).2; omega)
        linarith [hL_pos (i + 1) (mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hi).2; omega⟩)]
    exact hgen m i hi hm
  have hprop_all : ∀ idx : Fin trows.length,
      trows[idx.val].prep ∈ Icc 1 g ∧
      1 ≤ trows[idx.val].level ∧
      trows[idx.val].level ≤ d trows[idx.val].prep + 1 ∧
      trows[idx.val].data.exponent * 2 ^ trows[idx.val].level ≤ (2 * 2 ^ 15) * 2 ^ (d trows[idx.val].prep + 1) := by
    intro idx
    have hmem := List.getElem_mem idx.isLt
    have hp := trace.tagged_exponent (2 ^ 15) trows[idx.val] hmem
    exact ⟨mem_Icc.2 ⟨hp.1, hp.2.1⟩, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  let C₁ := Classical.choose rejection_coefficient_bound
  have hC₁_nn : 0 ≤ C₁ := (Classical.choose_spec rejection_coefficient_bound).1
  have hC₁_b := (Classical.choose_spec rejection_coefficient_bound).2
  let C₀ : ℝ := (2 : ℝ) ^ 73 * Cp * C₁
  have _hC₀_nn : 0 ≤ C₀ := by positivity
  have htot : (∑ idx : Fin trows.length, h_fn idx * eps_fn idx) ≤
      C₀ / u_g ^ 3 * (∑ idx : Fin trows.length, R_fn idx) +
      (∑ idx : Fin trows.length, h_fn idx * err_fn idx) := by
    have h1 : ∀ idx : Fin trows.length,
        h_fn idx * eps_fn idx ≤
          (2 : ℝ) ^ 73 * Cp * ((j_fn idx : ℝ) ^ 2 * (1 / Real.sqrt 2) ^ (j_fn idx) / (u_fn idx) ^ 3) * R_fn idx +
          h_fn idx * err_fn idx := by
      intro idx
      have hu_ge : u_g ≤ u_fn idx :=
        div_le_div_of_nonneg_right (Real.log_le_log (hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩))
          (hL_mono _ (hprop_all idx).1)) hlog2.le
      have hu_idx_pos : 0 < u_fn idx := hug_pos.trans_le hu_ge
      have hth : (u_fn idx) ^ 4 * (1 / Real.sqrt 2) ^ (j_fn idx) * K_fn idx / Wold_row idx ≤ θ_fn idx := by
        dsimp only [u_fn, j_fn, K_fn, θ_fn]; unfold thetaLevel
        refine (le_max_right _ _).trans_eq' ?_
        have hpow : (1 / Real.sqrt 2 : ℝ) ^ trows[idx.val].level = (2 : ℝ) ^ (-(trows[idx.val].level : ℝ) / 2) := by
          rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        rw [hpow]; ring
      have hexp_b : h_fn idx ≤ (2 : ℝ) ^ 73 * L_fn idx * u_fn idx * ((1 / Real.sqrt 2) ^ (j_fn idx)) ^ 2 := by
        dsimp only [h_fn, L_fn, u_fn, j_fn]
        have hp := hprop_all idx
        have hpow_sq : ((1 / Real.sqrt 2 : ℝ) ^ trows[idx.val].level) ^ 2 = ((2 : ℝ) ^ trows[idx.val].level)⁻¹ := by
          rw [one_div, inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
        rw [hpow_sq]
        have hexp_R : (trows[idx.val].data.exponent : ℝ) * (2 : ℝ) ^ trows[idx.val].level ≤
            2 * ((2 ^ 16 * 2 ^ d trows[idx.val].prep : ℕ) : ℝ) := by
          have hcast : ((trows[idx.val].data.exponent * 2 ^ trows[idx.val].level : ℕ) : ℝ) ≤
              (((2 * 2 ^ 15) * 2 ^ (d trows[idx.val].prep + 1) : ℕ) : ℝ) := Nat.cast_le.2 hp.2.2.2
          have hrhs : (((2 * 2 ^ 15) * 2 ^ (d trows[idx.val].prep + 1) : ℕ) : ℝ) =
              2 * ((2 ^ 16 * 2 ^ d trows[idx.val].prep : ℕ) : ℝ) := by
            push_cast; rw [pow_succ]; ring
          rw [hrhs] at hcast
          simpa using hcast
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ trows[idx.val].level := by positivity
        have hdiv : (trows[idx.val].data.exponent : ℝ) ≤
            (2 * ((2 ^ 16 * 2 ^ d trows[idx.val].prep : ℕ) : ℝ)) * ((2 : ℝ) ^ trows[idx.val].level)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hpos2]; exact hexp_R
        refine hdiv.trans ?_
        have hub2 : 2 * ((2 ^ 16 * 2 ^ d trows[idx.val].prep : ℕ) : ℝ) ≤
            (2 : ℝ) ^ 73 * L trows[idx.val].prep * (Real.log (L trows[idx.val].prep) / Real.log 2) := by
          have h1 := hd_ub _ hp.1
          linarith
        exact mul_le_mul_of_nonneg_right hub2 (by positivity)
      have heps_nn : 0 ≤ eps_fn idx := by
        have hmem := List.getElem_mem idx.isLt
        have hrow_mem : trows[idx.val].data ∈ trace.tree.rows (2 ^ 15) := by
          rw [← trace.tagged_rows (2 ^ 15)]
          exact List.mem_map.2 ⟨trows[idx.val], hmem, rfl⟩
        exact trace.tree.rows_eps_nonneg (2 ^ 15) _ hrow_mem
      exact rejection_cost_one (j_fn idx) (u_fn idx) ((1 / Real.sqrt 2) ^ (j_fn idx))
        (K_fn idx) (Wold_row idx) (L_fn idx) (θ_fn idx) (R_fn idx) (eps_fn idx) (h_fn idx)
        ((2 : ℝ) ^ 73) Cp (err_fn idx)
        (Nat.cast_nonneg _) hu_idx_pos (by positivity) (by dsimp only [K_fn]; linarith) (hWold_pos idx)
        (hL_pos _ (hprop_all idx).1)
        (thetaLevel_pos K_real (L trows[idx.val].prep) (Wold_row idx) trows[idx.val].level (hL_pos _ (hprop_all idx).1))
        (div_nonneg (hR_nn idx) (sq_nonneg K_real)) heps_nn (Nat.cast_nonneg _)
        (by positivity) hCp (mul_nonneg hCerr (add_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)))
        hth hexp_b (heps_row idx)
    have hsum1 := sum_le_sum (s := (univ : Finset (Fin trows.length))) (fun idx _ => h1 idx)
    rw [sum_add_distrib] at hsum1
    have hsum_pull : (∑ idx : Fin trows.length, (2 : ℝ) ^ 73 * Cp *
          ((j_fn idx : ℝ) ^ 2 * (1 / Real.sqrt 2) ^ (j_fn idx) / (u_fn idx) ^ 3) * R_fn idx) =
        ((2 : ℝ) ^ 73 * Cp) * (∑ idx : Fin trows.length,
          ((j_fn idx : ℝ) ^ 2 * (1 / Real.sqrt 2) ^ (j_fn idx) / (u_fn idx) ^ 3) * R_fn idx) := by
      rw [mul_sum]
      exact sum_congr rfl (fun idx _ => by rw [mul_assoc])
    have h2 : (∑ idx : Fin trows.length, ((j_fn idx : ℝ) ^ 2 * (1 / Real.sqrt 2) ^ (j_fn idx) / (u_fn idx) ^ 3) * R_fn idx) ≤
        C₁ / u_g ^ 3 * (∑ idx : Fin trows.length, R_fn idx) := by
      rw [mul_sum]
      apply sum_le_sum
      intro idx _
      have hu_ge : u_g ≤ u_fn idx :=
        div_le_div_of_nonneg_right (Real.log_le_log (hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩))
          (hL_mono _ (hprop_all idx).1)) hlog2.le
      have hu_idx_pos : 0 < u_fn idx := hug_pos.trans_le hu_ge
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (hR_nn idx) (sq_nonneg K_real))
      exact (div_le_div_of_nonneg_right (hC₁_b (j_fn idx)) (pow_nonneg hu_idx_pos.le 3)).trans
        (div_le_div_of_nonneg_left hC₁_nn (pow_pos hug_pos 3) (pow_le_pow_left₀ hug_pos.le hu_ge 3))
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 : ℝ) ^ 73 * Cp)
    have h4 : ((2 : ℝ) ^ 73 * Cp) * (C₁ / u_g ^ 3 * ∑ idx : Fin trows.length, R_fn idx) =
        C₀ / u_g ^ 3 * (∑ idx : Fin trows.length, R_fn idx) := by
      dsimp only [C₀]; ring
    linarith
  have htree_eq : ((trace.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum =
      ∑ idx : Fin trows.length, h_fn idx * eps_fn idx := by
    rw [← trace.tagged_rows (2 ^ 15), List.map_map]
    exact list_sum_rows trows (fun tr => (tr.data.exponent : ℝ) * tr.data.eps)
  rw [htree_eq]
  have herr_sum := tagged_rows_err_sum trace L n_real hg (by linarith) hL_ge hstep hd_ub
  have herr_mul : (∑ idx : Fin trows.length, h_fn idx * err_fn idx) ≤
      C_err * ((2 : ℝ) ^ 74 * ((u_g / L g) / (1 - Real.sqrt (2 / 3)) +
        3 * L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ))) := by
    have hpull : (∑ idx : Fin trows.length, h_fn idx * err_fn idx) =
        C_err * (∑ idx : Fin trows.length,
          (trows[idx.val].data.exponent : ℝ) * (1 / (L trows[idx.val].prep) ^ 2 + n_real ^ (-1 / 10 : ℝ))) := by
      rw [mul_sum]; apply sum_congr rfl; intro idx _; dsimp only [h_fn, err_fn]; ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left herr_sum hCerr
  have hR_sum_eq : (∑ idx : Fin trows.length, R_fn idx) = (∑ idx : Fin trows.length, R_row idx) / K_real ^ 2 := by
    dsimp only [R_fn]; rw [← sum_div]
  let C_base : ℝ := max (C₀ + 1) (C_err * (2 : ℝ) ^ 74 * max (1 / (1 - Real.sqrt (2 / 3))) 3)
  change 16 * Real.log 2 * (∑ idx : Fin trows.length, h_fn idx * eps_fn idx) ≤
    (16 * Real.log 2 * C_base) * _
  have hsum_R_nn : 0 ≤ (∑ idx : Fin trows.length, R_row idx) / K_real ^ 2 :=
    div_nonneg (sum_nonneg (fun idx _ => hR_nn idx)) (sq_nonneg K_real)
  have hterm1 : C₀ / u_g ^ 3 * ((∑ idx : Fin trows.length, R_row idx) / K_real ^ 2) ≤
      C_base * ((1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_row idx) / K_real ^ 2)) := by
    have hC0_le : C₀ ≤ C_base := (by linarith : C₀ ≤ C₀ + 1).trans (le_max_left _ _)
    have h1 : C₀ / u_g ^ 3 ≤ C_base * (1 / u_g ^ 3) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hC0_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hsum_R_nn
    linarith [show C_base * (1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_row idx) / K_real ^ 2) =
      C_base * ((1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_row idx) / K_real ^ 2)) by ring]
  have hterm2 : C_err * ((2 : ℝ) ^ 74 * ((u_g / L g) / (1 - Real.sqrt (2 / 3)) +
      3 * L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ))) ≤
      C_base * (u_g / L g + L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ)) := by
    have hC_ge : C_err * (2 : ℝ) ^ 74 * max (1 / (1 - Real.sqrt (2 / 3))) 3 ≤ C_base := le_max_right _ _
    have h1_le : C_err * (2 : ℝ) ^ 74 * (1 / (1 - Real.sqrt (2 / 3))) ≤ C_base :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hC_ge
    have h3_le : C_err * (2 : ℝ) ^ 74 * 3 ≤ C_base :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hC_ge
    have hugLg_nn : 0 ≤ u_g / L g := div_nonneg hug_pos.le (hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩)).le
    have hL1_nn : 0 ≤ L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ) := by
      have h1 := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
      have h2 : 0 ≤ Real.log (L 1) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith [hL_ge 1 (mem_Icc.2 ⟨le_rfl, hg⟩)])) hlog2.le
      exact mul_nonneg (mul_nonneg h1.le h2) (Real.rpow_nonneg (by linarith) _)
    have ha := mul_le_mul_of_nonneg_right h1_le hugLg_nn
    have hb := mul_le_mul_of_nonneg_right h3_le hL1_nn
    linarith [show C_err * ((2 : ℝ) ^ 74 * ((u_g / L g) / (1 - Real.sqrt (2 / 3)) +
      3 * L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ))) =
      C_err * (2 : ℝ) ^ 74 * (1 / (1 - Real.sqrt (2 / 3))) * (u_g / L g) +
      C_err * (2 : ℝ) ^ 74 * 3 * (L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ)) by ring]
  have htot' : (∑ idx : Fin trows.length, h_fn idx * eps_fn idx) ≤
      C_base * ((1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_row idx) / K_real ^ 2) +
        u_g / L g + L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ)) := by
    rw [hR_sum_eq] at htot
    linarith
  have hmul := mul_le_mul_of_nonneg_left htot' (by positivity : 0 ≤ 16 * Real.log 2)
  linarith [show 16 * Real.log 2 * (C_base * ((1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_row idx) / K_real ^ 2) +
    u_g / L g + L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ))) =
    (16 * Real.log 2 * C_base) * ((1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_row idx) / K_real ^ 2) +
      u_g / L g + L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ)) by ring]

end
end MultiplicationBudget.RollingFourier
