module

public import RollingFourier.PrepSchedule

public import PhysicalSupport
public import HundredNumerics
@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter ActivationBudget CutRanks Variations Specialization LocalFlags
open scoped NNReal
noncomputable section

def allowed {K : Type} [Field K] [CharZero K] (P : Route K)
    (W : Finset ℕ) (scale θ : ℝ) (u : ℕ) : Prop :=
  u ∈ W ∧ (isDeficient P W scale θ ∨
    u ∈ CostWindows.candidates W (fun i => (P.loss ⊤ i : ℝ)) scale θ)

theorem selectWindow100 {K : Type} [Field K] [CharZero K] (P : Route K) (n : ℕ)
    (start stop : ℕ) (K_real θ : ℝ) (hK : 0 < K_real) (hθ0 : 0 < θ) (hθ2 : θ ≤ 2)
    (W : Finset ℕ) (hW_sub : W ⊆ availGates P K_real start stop) (hW_ne : W.Nonempty) :
    ∃ win : GateWindow P n,
      win.cut = stop - start ∧
      (∀ i < win.N, allowed P W K_real θ (start + win.gate i)) ∧
      (∀ i < win.N, P.loss ⊤ (start + win.gate i) < ⌈128 * K_real⌉₊ + 1) ∧
      (∀ i < win.N, (P.loss ⊤ (start + win.gate i) : ℝ) ≤ 128 * K_real) ∧
      θ * (W.card : ℝ) / 8 ≤ (win.N : ℝ) ∧
      win.N ≤ W.card ∧
      ((∀ i < win.N, 2 * K_real - (P.loss ⊤ (start + win.gate i) : ℝ) ≤ θ * K_real) ∨
        isDeficient P W K_real θ) := by
  classical
  have hW_Ico : W ⊆ Ico start stop := hW_sub.trans (filter_subset _ _)
  let C := CostWindows.candidates W (fun i => (P.loss ⊤ i : ℝ)) K_real θ
  by_cases hdef : isDeficient P W K_real θ
  · -- Deficient fallback: use all of W
    let win := gateWinFromFinset P n start stop W hW_Ico hW_ne
    refine ⟨win, rfl, fun i hi => ⟨gateWinFromFinset_mem P n start stop W hW_Ico hW_ne hi, Or.inl hdef⟩, ?_, ?_, ?_, le_rfl, Or.inr hdef⟩
    · intro i hi
      have hmem := hW_sub (gateWinFromFinset_mem P n start stop W hW_Ico hW_ne hi)
      have hle : (P.loss ⊤ (start + win.gate i) : ℝ) ≤ 128 * K_real := (mem_filter.1 hmem).2
      have hceil : 128 * K_real ≤ (⌈128 * K_real⌉₊ : ℝ) := Nat.le_ceil _
      have hltR : (P.loss ⊤ (start + win.gate i) : ℝ) < ((⌈128 * K_real⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hltR
    · intro i hi
      exact (mem_filter.1 (hW_sub (gateWinFromFinset_mem P n start stop W hW_Ico hW_ne hi))).2
    · change θ * (W.card : ℝ) / 8 ≤ (W.card : ℝ)
      nlinarith [Nat.cast_nonneg (α := ℝ) W.card]
  · -- Non-deficient: use C = CostWindows.candidates W (loss) K_real θ
    have hC_card : θ * (W.card : ℝ) / 8 ≤ (C.card : ℝ) := by
      unfold isDeficient at hdef
      exact not_lt.1 hdef
    have hC_ne : C.Nonempty := by
      rw [← card_pos]
      have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.2 (card_pos.2 hW_ne)
      have hpos : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hC_card
      exact_mod_cast hpos
    have hC_sub_W : C ⊆ W := filter_subset _ _
    have hC_Ico : C ⊆ Ico start stop := hC_sub_W.trans hW_Ico
    let win := gateWinFromFinset P n start stop C hC_Ico hC_ne
    refine ⟨win, rfl, fun i hi => ⟨hC_sub_W (gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi), Or.inr (gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi)⟩,
      ?_, ?_, hC_card, card_le_card hC_sub_W, Or.inl ?_⟩
    · intro i hi
      have hmem := hW_sub (hC_sub_W (gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi))
      have hle : (P.loss ⊤ (start + win.gate i) : ℝ) ≤ 128 * K_real := (mem_filter.1 hmem).2
      have hceil : 128 * K_real ≤ (⌈128 * K_real⌉₊ : ℝ) := Nat.le_ceil _
      have hltR : (P.loss ⊤ (start + win.gate i) : ℝ) < ((⌈128 * K_real⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hltR
    · intro i hi
      exact (mem_filter.1 (hW_sub (hC_sub_W (gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi)))).2
    · intro i hi
      have hmemC := gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi
      have htgt : (P.loss ⊤ (start + win.gate i) : ℝ) / K_real ∈ CostWindows.target θ :=
        (mem_filter.1 hmemC).2
      have hlb : 2 - θ < (P.loss ⊤ (start + win.gate i) : ℝ) / K_real := htgt.1
      have hmul : (2 - θ) * K_real < (P.loss ⊤ (start + win.gate i) : ℝ) :=
        (lt_div_iff₀ hK).1 hlb
      linarith

#print axioms selectWindow100

/-- Single rolling level `j = j0 + 1` executed on scheduled window `[w_start, w_end)` with warmup `[w_end, warm_end)`.
Eliminates ALL v3 hypothesis-supplied windows and numerical assumptions by calling `selectWindow`,
`asymp_step_numerics`, and `canonical_step_v4`. -/
theorem run_level_physical_support {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound p_cut j M q_prev : ℕ} {L_p Wold s₀_step δ_merge : ℝ}
    (valid : P.Valid bound n)
    (w_start w_end warm_end : ℕ)
    (hw_ord : w_start < w_end ∧ w_end < warm_end ∧ warm_end ≤ p_cut ∧ p_cut ≤ n)
    (s : Reach P w_start)
    (p_law q_law ζ_law : Law)
    (xp : p_law.A → ℕ) (yq : q_law.A → ℕ)
    (hxp_eq : ∀ a, p_law.x a = (xp a : ℤ))
    (hyq_eq : ∀ b, q_law.x b = (yq b : ℤ))
    (hcard_p : (lawSupport p_law).card ≤ n)
    (hcard_q : (lawSupport q_law).card ≤ n)
    (hcard_ζ : (lawSupport ζ_law).card ≤ n)
    (hn : N₀_sched ≤ (n : ℝ))
    (hL_pos : 0 < L_p) (hL_log : (2 : ℝ) ^ (22 : ℕ) ≤ logTwo L_p) (hL_ub : L_p ≤ logTwo (n : ℝ))
    (hj : 1 ≤ j) (hj_ub : (j : ℝ) ≤ 3 * logTwo L_p + 1)
    (hWold_ge : (2 : ℝ) ^ 28 * ((n : ℝ) / logTwo (n : ℝ)) ≤ Wold)
    (hWold_theta : ((n : ℝ) / logTwo (n : ℝ)) * L_p ^ (1 / (32 * Real.sqrt (j : ℝ))) ≤ Wold ∨
      (((n : ℝ) / logTwo (n : ℝ)) ≤ Wold ∧ L_p ≤ (2 : ℝ) ^ j))
    (hs0_nn : 0 ≤ s₀_step) (hs0_le : s₀_step ≤ 2 * (((n : ℝ) / logTwo (n : ℝ)) / L_p ^ 2))
    (hq_prev : ((n : ℝ) / logTwo (n : ℝ)) ≤ (q_prev : ℝ) ∧ q_prev ≤ n)
    (hW_card : (availGates P ((n : ℝ) / logTwo (n : ℝ)) w_start w_end).card =
      ⌊L_p * ((n : ℝ) / logTwo (n : ℝ)) / (100 * (j : ℝ) ^ 2)⌋₊)
    (hwarm_card : ⌈128 * ((n : ℝ) / logTwo (n : ℝ))⌉₊ + 1 ≤
      (availGates P ((n : ℝ) / logTwo (n : ℝ)) w_end warm_end).card)
    (hM : ⌈128 * ((n : ℝ) / logTwo (n : ℝ))⌉₊ + 1 ≤ (s.val.filter fun a => M ≤ a).card)
    (hxp : ∀ a, xp a ∈ s.val ∧ 0 < xp a ∧ xp a ≤ M)
    (hyq : ∀ b, yq b ∈ s.val ∧ 0 < yq b ∧ yq b ≤ M)
    (hsmall₁ : ∀ U : Finset ℤ, U.card < ⌈128 * ((n : ℝ) / logTwo (n : ℝ))⌉₊ + 1 →
      setMass p_law.w p_law.x U ≤ 16 * ((U.card : ℝ) + s₀_step) / Wold)
    (hsmall₂ : ∀ U : Finset ℤ, U.card < ⌈128 * ((n : ℝ) / logTwo (n : ℝ))⌉₊ + 1 →
      setMass q_law.w q_law.x U ≤ 16 * ((U.card : ℝ) + s₀_step) / Wold)
    (hcap_in : ∀ z : ℤ, OriginalOuter.atom (p_law.combine q_law).w (p_law.combine q_law).x z ≤
      2 * (1.01 : ℝ) ^ (j - 1) / (L_p * ((n : ℝ) / logTwo (n : ℝ))))
    (hδ_merge : 0 ≤ δ_merge)
    (hδ_bound : δ_merge = 1e-3 / (L_p * ((n : ℝ) / logTwo (n : ℝ))) ∨ δ_merge = 1)
    (hD_old : ∀ z : ℤ, OriginalOuter.atom ζ_law.w ζ_law.x z ≤
      (canonBMult (2 * q_prev) : ℝ) / (q_prev : ℝ)) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    let D := ⌈128 * K_real⌉₊ + 1
    let quota := poolSize K_real L_p j
    let θ := thetaLevel K_real L_p Wold j
    let W := availGates P K_real w_start w_end
    ∃ (act_lvl : ℕ → Option (ℕ × ℕ)) (r : RetainedLevel (p_law.combine q_law))
      (posSet : Finset ℕ) (R_ord : ℝ),
      let s_next := replayPrefix valid s act_lvl (warm_end - w_start) (by omega)
      s.val ⊆ s_next.val ∧
      D ≤ (s_next.val.filter fun a => 2 * M ≤ a).card ∧
      (r.S.card = quota ∧ Fintype.card r.out.A = quota ∧ r.T ≤ 2 * quota ∧ r.eps ≤ 1e-4) ∧
      (0 ≤ R_ord ∧
        R_ord ≤ ∑ k ∈ (range (warm_end - w_start)).filter (fun k => act_lvl k = none),
          routeOrdinaryLoss valid s act_lvl k) ∧
      (posSet.card = quota ∧
        (∀ u ∈ posSet, allowed P W K_real θ u) ∧
        (∀ k < warm_end - w_start, (act_lvl k).isSome = true ↔ w_start + k ∈ posSet)) ∧
      ((∀ u ∈ posSet, 2 * K_real - (P.loss ⊤ u : ℝ) ≤ θ * K_real) ∨
        isDeficient P W K_real θ) ∧
      (∃ x_out : r.out.A → ℕ,
        (∀ a, r.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_next.val ∧ 0 < x_out a ∧ x_out a ≤ 2 * M)) ∧
      (∀ b, canonB0 K_real L_p ≤ b → b ≤ max (canonB0 K_real L_p) (max D ⌈128 * K_real⌉₊) →
        ¬ ∃ J : Finset (Fin r.T), J.card = 16 * b ∧ (J.image r.sample).card ≤ b) ∧
      (∀ U : Finset ℤ, U.card < D →
        setMass r.out.w r.out.x U ≤ 16 * ((U.card : ℝ) + (canonB0 K_real L_p : ℝ)) / (quota : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom r.out.w r.out.x z ≤ (canonBMult (2 * quota) : ℝ) / (quota : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
        (fun ab => r.sample ab.1 + r.sample ab.2) z ≤ canonCap K_real L_p j) ∧
      (∀ z : ℤ, OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z ≤
        2 * (1.01 : ℝ) ^ j / (L_p * K_real)) ∧
      (∀ z : ℤ, OriginalOuter.atom (r.out.combine ζ_law).w (r.out.combine ζ_law).x z ≤
        (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real) + δ_merge)) ∧
      (∀ h : ℕ, 96 ≤ 2 * h →
        (r.row h).rel = (n : ℝ) ^ (-1 / 5 : ℝ) ∧
        (r.row h).err ≤ 2 * (n : ℝ) ^ (-12 : ℝ) ∧
        (r.row h).eps ≤
          102400 * ((j : ℝ) ^ 2 * K_real / (θ * L_p * Wold)) * (R_ord / K_real ^ 2) +
          386 * (1 / L_p ^ 2 + (n : ℝ) ^ (-1 / 10 : ℝ))) := by
  classical
  intro K_real D quota θ W
  have hn_10000 : (2 : ℝ) ^ (10000 : ℕ) ≤ (n : ℝ) := N₀_sched_ge_pow10000.trans hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hl1, _⟩ := log2_bounds
  have hn_ge256 : (256 : ℝ) ≤ (n : ℝ) :=
    (show (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 8 ≤ 10000)).trans hn_10000)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge256]
  have ht_pos : 0 < logTwo (n : ℝ) := by
    unfold logTwo; exact div_pos (Real.log_pos (by linarith only [hn_ge256])) hlog2
  have hK_pos : 0 < K_real := div_pos hn_pos ht_pos
  have hK_ge1 : 1 ≤ K_real := by
    have h1 := logTwo_le_rpow (n : ℝ) (1 / 2) hn_pos (by norm_num)
    have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by linarith only [hl1]
    have ht_le : logTwo (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine h1.trans ?_; rw [div_le_iff₀ (by positivity)]
      nlinarith only [h2, Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)]
    have hn12 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hn_ge256 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      have h16 : (16 : ℝ) ^ (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) = 16 := by norm_num
      linarith only [this, h16]
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    exact (one_le_div ht_pos).2 (by nlinarith only [ht_le, hn12, hsq])
  have hθ_pos : 0 < θ := thetaLevel_pos K_real L_p Wold j hL_pos
  have hθ_le1 : θ ≤ 1 := thetaLevel_le_one K_real L_p Wold j hK_pos hL_pos hL_log hj hWold_theta
  have hθ_le2 : θ ≤ 2 := by linarith only [hθ_le1]
  -- W is nonempty because ⌊L_p * K_real / (100 * j^2)⌋₊ ≥ 1
  have hW_ne : W.Nonempty := by
    rw [← card_pos, hW_card]
    apply Nat.floor_pos.2
    rw [one_le_div (by positivity)]
    have hL_eq : L_p = (2 : ℝ) ^ (logTwo L_p) := by
      unfold logTwo
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ hlog2.ne', Real.exp_log hL_pos]
    have hL100 : (2 : ℝ) ^ (100 : ℕ) ≤ L_p := by
      rw [hL_eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans (by norm_num) hL_log)
    have hj_le : (j : ℝ) ≤ 4 * logTwo L_p := by linarith only [hj_ub, hL_log]
    have hlog_le : logTwo L_p ≤ 16 * L_p ^ (1 / 8 : ℝ) := by
      have h := logTwo_le_rpow L_p (1 / 8) hL_pos (by norm_num)
      have h2 : (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) * Real.log 2 := by linarith only [hl1]
      refine h.trans ?_; rw [div_le_iff₀ (by positivity)]
      nlinarith only [h2, Real.rpow_pos_of_pos hL_pos (1 / 8 : ℝ)]
    have hj2 : (j : ℝ) ^ 2 ≤ (64 * L_p ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hj_le, hlog_le]) 2
    have h64 : (64 * L_p ^ (1 / 8 : ℝ)) ^ 2 = 4096 * L_p ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (L_p ^ (1 / 8 : ℝ)), ← Real.rpow_mul hL_pos.le]; norm_num
    have hmul : L_p = L_p ^ (1 / 4 : ℝ) * L_p ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hL34 : (100 * 4096 : ℝ) ≤ L_p ^ (3 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL100 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      refine le_trans ?_ h
      have : (100 * 4096 : ℝ) ≤ (2 : ℝ) ^ (19 : ℝ) := by norm_num
      refine this.trans ?_; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpos14 : 0 ≤ L_p ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL_pos.le _
    have hstep : 100 * (j : ℝ) ^ 2 ≤ L_p := by
      calc 100 * (j : ℝ) ^ 2
          ≤ 100 * (4096 * L_p ^ (1 / 4 : ℝ)) := by nlinarith only [hj2, h64]
        _ = (100 * 4096 : ℝ) * L_p ^ (1 / 4 : ℝ) := by ring
        _ ≤ L_p ^ (3 / 4 : ℝ) * L_p ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hL34 hpos14
        _ = L_p ^ (1 / 4 : ℝ) * L_p ^ (3 / 4 : ℝ) := by ring
        _ = L_p := hmul.symm
    nlinarith only [hstep, hL_pos, hK_ge1]
  -- Select candidate or deficient fallback GateWindow on [w_start, w_end)
  obtain ⟨win₀, hwin₀_cut, hwin₀_mem, hwin₀_cost, hwin₀_fee, hwin₀_lb, hwin₀_ub, hwin₀_def⟩ :=
    selectWindow100 P n w_start w_end K_real θ hK_pos hθ_pos hθ_le2 W Subset.rfl hW_ne
  -- Attach exact warmup length `warm_end - w_end` to `win₀` and map `i ≥ win₀.N` past `n`
  let win : GateWindow P n :=
    { N := win₀.N
      hN := win₀.hN
      cut := win₀.cut
      warm := warm_end - w_end
      gate := fun i => if i < win₀.N then win₀.gate i else n + i
      hg := by
        intro i j hij
        by_cases hi : i < win₀.N
        · by_cases hj : j < win₀.N
          · simp only [hi, hj, ↓reduceIte]; exact win₀.hg hij
          · simp only [hi, hj, ↓reduceIte]
            have hlt := win₀.hgate i hi
            omega
        · have hj : ¬ j < win₀.N := by omega
          simp only [hi, hj, ↓reduceIte]; omega
      hgate := by
        intro i hi
        simp only [hi, ↓reduceIte]
        exact win₀.hgate i hi }
  have hcut_warm_eq : win.cut + win.warm = warm_end - w_start := by
    dsimp only [win]; rw [hwin₀_cut]; omega
  have hcut_warm_le : w_start + (win.cut + win.warm) ≤ n := by omega
  -- Support cardinality bound for pairMergeSupport
  have hV_card : (pairMergeSupport p_law q_law ζ_law).card ≤ 2 * n ^ 4 := by
    have h1 := pairMergeSupport_card_le_physical p_law q_law ζ_law
    have h2 : ((lawSupport p_law).card * (lawSupport q_law).card) ^ 2 ≤ n ^ 4 := by
      have ha : (lawSupport p_law).card * (lawSupport q_law).card ≤ n * n := Nat.mul_le_mul hcard_p hcard_q
      have hb := Nat.pow_le_pow_left ha 2
      have hc : (n * n) ^ 2 = n ^ 4 := by ring
      omega
    have h3 : (lawSupport p_law).card * (lawSupport q_law).card * (lawSupport ζ_law).card ≤ n ^ 4 := by
      have ha : (lawSupport p_law).card * (lawSupport q_law).card * (lawSupport ζ_law).card ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul hcard_p hcard_q) hcard_ζ
      have hn1 : 1 ≤ n := by
        have : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge256]
        exact_mod_cast this
      have hb : n * n * n ≤ n ^ 4 := by
        calc n * n * n = n ^ 3 * 1 := by ring
          _ ≤ n ^ 3 * n := Nat.mul_le_mul_left _ hn1
          _ = n ^ 4 := by ring
      omega
    omega
  -- Invoke asymp_step_numerics to derive ALL 12 numerical hypotheses
  have hW_win : θ * (⌊L_p * K_real / (100 * (j : ℝ) ^ 2)⌋₊ : ℝ) / 8 ≤ (win.N : ℝ) ∧
      win.N ≤ ⌊L_p * K_real / (100 * (j : ℝ) ^ 2)⌋₊ := by
    have hW_card' : W.card = ⌊L_p * K_real / (100 * (j : ℝ) ^ 2)⌋₊ := hW_card
    refine ⟨?_, ?_⟩
    · simpa [win, hW_card'] using hwin₀_lb
    · simpa [win, hW_card'] using hwin₀_ub
  obtain ⟨hL_ge20, hKL2, _, hq_ge, _, h4qN, hN_theta, hN_err, hN_ub, hT5, hT6, hT7_small⟩ :=
    asymp_step_numerics100 n j win.N (pairMergeSupport p_law q_law ζ_law).card q_prev L_p Wold
      hn_10000 hL_pos hL_log hL_ub hj hj_ub hW_win hV_card hq_prev
  have hT7 : Real.log (20 * (quota : ℝ) * ((pairMergeSupport p_law q_law ζ_law).card : ℝ) + 1) ≤
      (quota : ℝ) * δ_merge ^ 2 / (2 * ((canonBMult (2 * q_prev) : ℝ) / (q_prev : ℝ)) ^ 2) := by
    rcases hδ_bound with rfl | rfl
    · exact hT7_small
    · refine hT7_small.trans ?_
      have hLK_ge1 : (1 : ℝ) ≤ L_p * K_real := by
        have h1 : (1 : ℝ) ≤ L_p := le_trans (by norm_num) hL_ge20
        nlinarith only [h1, hK_ge1]
      have hsq : (1e-3 / (L_p * K_real)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_one (by positivity)]
        linarith only [hLK_ge1]
      have hD_pos : 0 < (canonBMult (2 * q_prev) : ℝ) / (q_prev : ℝ) := by
        have hb := canonBMult_pos (2 * q_prev)
        have hqp : (0 : ℝ) < (q_prev : ℝ) := lt_of_lt_of_le hK_pos hq_prev.1
        positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)) (by positivity)
  -- Warmup witness from hwarm_card
  have hwarm : ∃ G_w : Finset ℕ,
      (∀ i < win.warm, i ∈ G_w → P.loss ⊤ (w_start + win.cut + i) < D) ∧
      D ≤ ((range win.warm).filter fun i => i ∈ G_w).card := by
    let G_w := (range win.warm).filter (fun i => (P.loss ⊤ (w_start + win.cut + i) : ℝ) ≤ 128 * K_real)
    refine ⟨G_w, ?_, ?_⟩
    · intro i _ hi
      have hle : (P.loss ⊤ (w_start + win.cut + i) : ℝ) ≤ 128 * K_real := (mem_filter.1 hi).2
      have hceil : 128 * K_real ≤ (⌈128 * K_real⌉₊ : ℝ) := Nat.le_ceil _
      have hltR : (P.loss ⊤ (w_start + win.cut + i) : ℝ) < (D : ℝ) := by
        dsimp only [D]; push_cast; linarith only [hle, hceil]
      exact_mod_cast hltR
    · have hfilt : (range win.warm).filter (fun i => i ∈ G_w) = G_w := by
        ext i; simp only [mem_filter, G_w]; tauto
      rw [hfilt]
      have hbij : G_w.card = (availGates P K_real w_end warm_end).card := by
        refine card_bij (fun i _ => w_end + i) ?_ ?_ ?_
        · intro i hi
          have ⟨h1, h2⟩ := mem_filter.1 hi
          have hlt : i < warm_end - w_end := mem_range.1 h1
          have heq : w_start + win.cut + i = w_end + i := by dsimp only [win]; rw [hwin₀_cut]; omega
          unfold availGates; rw [mem_filter, mem_Ico]
          exact ⟨⟨by omega, by omega⟩, by simpa [heq] using h2⟩
        · intro i₁ _ i₂ _ h; omega
        · intro x hx
          unfold availGates at hx; rw [mem_filter, mem_Ico] at hx
          refine ⟨x - w_end, ?_, by omega⟩
          rw [mem_filter, mem_range]
          have heq : w_start + win.cut + (x - w_end) = x := by dsimp only [win]; rw [hwin₀_cut]; omega
          exact ⟨by dsimp only [win]; omega, by simpa [heq] using hx.2⟩
      dsimp only [D, K_real] at hbij ⊢
      omega
  let B : ℝ≥0 := ⟨128 * K_real, by positivity⟩
  have hB_pos : 0 < (B : ℝ) := by change 0 < 128 * K_real; positivity
  have hB_le : (B : ℝ) ≤ 128 * K_real := le_rfl
  have hD_old_pos : 0 < (canonBMult (2 * q_prev) : ℝ) / (q_prev : ℝ) := by
    have hb := canonBMult_pos (2 * q_prev)
    have hqp : (0 : ℝ) < (q_prev : ℝ) := lt_of_lt_of_le hK_pos hq_prev.1
    positivity
  -- Call canonical_step_v4
  obtain ⟨act_win, r, posSet, R_ord, hs_sub, hM2, hr_card, hR_ord, hpos_info, hx_out,
      hpack, hsmall_out, hatom_out, hpair_pref, hself_out, hmerge_out, hrow_out⟩ :=
    canonical_step_v4 valid s win p_law q_law ζ_law xp yq hxp_eq hyq_eq
      L_p K_real (n : ℝ) Wold s₀_step ((canonBMult (2 * q_prev) : ℝ) / (q_prev : ℝ)) δ_merge B
      hcut_warm_le hj hj_ub hK_ge1 hL_ge20 hn_ge256 hKL2 hB_pos hB_le hWold_ge hq_ge
      hs0_nn hs0_le hM hxp hyq
      (fun i hi => by
        by_cases hlt : i < win₀.N
        · dsimp only [win] at hi ⊢; simp only [hlt, ↓reduceIte] at hi ⊢; exact hwin₀_cost i hlt
        · dsimp only [win] at hi; simp only [hlt, ↓reduceIte] at hi; omega)
      (fun i hi => by
        by_cases hlt : i < win₀.N
        · dsimp only [win] at hi ⊢; simp only [hlt, ↓reduceIte] at hi ⊢; exact hwin₀_fee i hlt
        · dsimp only [win] at hi; simp only [hlt, ↓reduceIte] at hi; omega)
      hwarm hsmall₁ hsmall₂ hcap_in hD_old_pos hδ_merge hD_old
      h4qN hN_theta hN_err hN_ub hT5 hT6 hT7
  -- Transport `win.cut + win.warm` to `warm_end - w_start` via `hcut_warm_eq`
  have hs_eq : (replayPrefix valid s act_win (warm_end - w_start) (by omega)).val =
      (replayPrefix valid s act_win (win.cut + win.warm) hcut_warm_le).val :=
    replayPrefix_congr_len valid s act_win hcut_warm_eq.symm (by omega) hcut_warm_le
  refine ⟨act_win, r, posSet, R_ord, ?_, ?_, hr_card, ?_, ?_, ?_, ?_, hpack, hsmall_out,
    hatom_out, hpair_pref, hself_out, hmerge_out, hrow_out⟩
  · rwa [hs_eq]
  · rwa [hs_eq]
  · refine ⟨hR_ord.1, ?_⟩
    simpa [hcut_warm_eq] using hR_ord.2
  · refine ⟨hpos_info.1, fun u hu => ?_, fun k hk => hpos_info.2.2 k (by omega)⟩
    obtain ⟨i, hi, rfl⟩ := hpos_info.2.1 u hu
    dsimp only [win] at hi ⊢
    simp only [hi, ↓reduceIte]
    exact hwin₀_mem i hi
  · rcases hwin₀_def with hgood | hdef
    · left
      intro u hu
      obtain ⟨i, hi, rfl⟩ := hpos_info.2.1 u hu
      dsimp only [win] at hi ⊢
      simp only [hi, ↓reduceIte]
      exact hgood i hi
    · exact Or.inr hdef
  · obtain ⟨x_out, hx1, hx2⟩ := hx_out
    exact ⟨x_out, hx1, fun a => by simpa [hs_eq] using hx2 a⟩

#print axioms run_level_physical_support
end
end MultiplicationBudget.RollingFourier.Printed100
