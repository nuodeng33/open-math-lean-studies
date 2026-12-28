module

public import RollingFourier.WindowConstruction
public import RollingFourier.EndToEnd

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter OriginalIndex WeightedSinc DiscreteFourier
open ActivationBudget ActivationPartition CutRanks Variations Specialization ProjectiveSections LocalFlags
open scoped NNReal
noncomputable section

set_option maxHeartbeats 800000 in
/-- Support-cardinality version of `canonical_step`: replaces `Icc 0 (4 * M_max)` with
`pairMergeSupport p_law q_law ζ_law` so `hT6`/`hT7` depend ONLY on support sizes `≤ n`
(completely independent of the maximum pivot degree `M` or `2^m`). -/
theorem canonical_step_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos D M j : ℕ} (valid : P.Valid bound n) (s : Reach P pos)
    (win : GateWindow P n)
    (p_law q_law ζ_law : Law)
    (xp : p_law.A → ℕ) (yq : q_law.A → ℕ)
    (hxp_eq : ∀ a, p_law.x a = (xp a : ℤ))
    (hyq_eq : ∀ b, q_law.x b = (yq b : ℤ))
    (L_p K_real n_real Wold s₀_step D_old δ_merge : ℝ) (B : ℝ≥0)
    (hcut_warm : pos + (win.cut + win.warm) ≤ n)
    (hj : 1 ≤ j) (hj_ub : (j : ℝ) ≤ 3 * (Real.log L_p / Real.log 2) + 1)
    (hK : 1 ≤ K_real) (hL : (2 : ℝ) ^ 20 ≤ L_p) (hn : 256 ≤ n_real)
    (hKL2 : L_p ^ 2 ≤ K_real)
    (hB_pos : 0 < (B : ℝ)) (hB_le : (B : ℝ) ≤ 128 * K_real)
    (hWold_ge : (2 : ℝ) ^ 28 * K_real ≤ Wold)
    (hq_ge : (2 : ℝ) ^ 28 * K_real ≤ (poolSize K_real L_p j : ℝ))
    (hs0_nn : 0 ≤ s₀_step) (hs0_le : s₀_step ≤ 2 * (K_real / L_p ^ 2))
    (hM : D ≤ (s.val.filter fun a => M ≤ a).card)
    (hxp : ∀ a, xp a ∈ s.val ∧ 0 < xp a ∧ xp a ≤ M)
    (hyq : ∀ b, yq b ∈ s.val ∧ 0 < yq b ∧ yq b ≤ M)
    (hcost : ∀ i, pos + win.gate i < n → P.loss ⊤ (pos + win.gate i) < D)
    (hfee : ∀ i, pos + win.gate i < n → (P.loss ⊤ (pos + win.gate i) : ℝ) ≤ B)
    (hwarm : ∃ G_w : Finset ℕ,
      (∀ i < win.warm, i ∈ G_w → P.loss ⊤ (pos + win.cut + i) < D) ∧
      D ≤ ((range win.warm).filter fun i => i ∈ G_w).card)
    (hsmall₁ : ∀ U : Finset ℤ, U.card < D → setMass p_law.w p_law.x U ≤ 16 * ((U.card : ℝ) + s₀_step) / Wold)
    (hsmall₂ : ∀ U : Finset ℤ, U.card < D → setMass q_law.w q_law.x U ≤ 16 * ((U.card : ℝ) + s₀_step) / Wold)
    (hcap_in : ∀ z : ℤ, OriginalOuter.atom (p_law.combine q_law).w (p_law.combine q_law).x z ≤
      2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real))
    (hD_old_pos : 0 < D_old) (hδ_merge : 0 ≤ δ_merge)
    (hD_old : ∀ z : ℤ, OriginalOuter.atom ζ_law.w ζ_law.x z ≤ D_old)
    (h4qN : 4 * poolSize K_real L_p j ≤ win.N)
    (hN_theta : (1 / 1600 : ℝ) * thetaLevel K_real L_p Wold j * L_p * K_real / (j : ℝ) ^ 2 ≤ (win.N : ℝ))
    (hN_err : (2 : ℝ) ^ 16 * L_p ^ 4 ≤ (win.N : ℝ))
    (hN_ub : 32 * L_p ^ 4 * (win.N : ℝ) ≤ (poolSize K_real L_p j : ℝ) ^ 2)
    (hT5 : Real.log (80 * (poolSize K_real L_p j : ℝ) / n_real ^ (-12 : ℝ) + 1) ≤
      (poolSize K_real L_p j : ℝ) * (n_real ^ (-9 / 20 : ℝ)) ^ 2 / 8)
    (hT6 : Real.log (20 * (poolSize K_real L_p j : ℝ) * ((pairMergeSupport p_law q_law ζ_law).card : ℝ) + 1) ≤
      (1e-3 : ℝ) ^ 2 * (poolSize K_real L_p j : ℝ) ^ 3 /
        (2 * L_p ^ 2 * K_real ^ 2 * (canonBMult (2 * poolSize K_real L_p j) : ℝ) ^ 2))
    (hT7 : Real.log (20 * (poolSize K_real L_p j : ℝ) * ((pairMergeSupport p_law q_law ζ_law).card : ℝ) + 1) ≤
      (poolSize K_real L_p j : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) :
    ∃ (act_win : ℕ → Option (ℕ × ℕ)) (r : RetainedLevel (p_law.combine q_law))
      (posSet : Finset ℕ) (R_ord : ℝ),
      let s_next := replayPrefix valid s act_win (win.cut + win.warm) hcut_warm
      let quota := poolSize K_real L_p j
      s.val ⊆ s_next.val ∧
      D ≤ (s_next.val.filter fun a => 2 * M ≤ a).card ∧
      (r.S.card = quota ∧ Fintype.card r.out.A = quota ∧ r.T ≤ 2 * quota ∧ r.eps ≤ 1e-4) ∧
      (0 ≤ R_ord ∧
        R_ord ≤ ∑ k ∈ (range (win.cut + win.warm)).filter (fun k => act_win k = none),
          routeOrdinaryLoss valid s act_win k) ∧
      (posSet.card = quota ∧
        (∀ u ∈ posSet, ∃ i < win.N, u = pos + win.gate i) ∧
        (∀ k < win.cut + win.warm, (act_win k).isSome = true ↔ pos + k ∈ posSet)) ∧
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
        (r.row h).rel = n_real ^ (-1 / 5 : ℝ) ∧
        (r.row h).err ≤ 2 * n_real ^ (-12 : ℝ) ∧
        (r.row h).eps ≤
          102400 * ((j : ℝ) ^ 2 * K_real / (thetaLevel K_real L_p Wold j * L_p * Wold)) *
            (R_ord / K_real ^ 2) +
          386 * (1 / L_p ^ 2 + n_real ^ (-1 / 10 : ℝ))) := by
  have hLp : 0 < L_p := (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le hL
  have hL1 : 1 ≤ L_p := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 20).trans hL
  have hKp : 0 < K_real := by linarith
  have hWold_pos : 0 < Wold := by linarith
  let quota := poolSize K_real L_p j
  have hquota_pos : 0 < quota := by
    exact_mod_cast (show (0 : ℝ) < (quota : ℝ) by dsimp only [quota]; linarith)
  have hquota_ge1 : 1 ≤ quota := hquota_pos
  have hNp_R : (0 : ℝ) < (win.N : ℝ) := by exact_mod_cast win.hN
  let α : ℝ := 2 * (quota : ℝ) / (win.N : ℝ)
  let ε : ℝ := 1e-4
  let Δw : ℝ := Real.sqrt (6 * (win.N : ℝ)) * (B : ℝ)
  let Δr : ℝ := Real.sqrt (6 * (win.N : ℝ))
  let cap_in : ℝ := 2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real)
  let b₀ : ℕ := canonB0 K_real L_p
  let bmax : ℕ := max b₀ (max D ⌈128 * K_real⌉₊)
  let b_mult : ℕ := canonBMult (2 * quota)
  let V : Finset ℤ := pairMergeSupport p_law q_law ζ_law
  let δ : ℝ := n_real ^ (-9 / 20 : ℝ)
  let s_cut : ℝ := n_real ^ (-1 / 4 : ℝ)
  let η_freq : ℝ := n_real ^ (-12 : ℝ)
  let Δ_pair : ℕ → ℝ := fun T => (1e-3 : ℝ) * (T : ℝ) ^ 2 / (L_p * K_real)
  have hcut : pos + win.cut ≤ n := by omega
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 / 2 := by
    dsimp only [α]
    rw [div_le_iff₀ hNp_R]
    have h4 : 4 * (quota : ℝ) ≤ (win.N : ℝ) := by exact_mod_cast h4qN
    linarith
  have hα_eq : α * (win.N : ℝ) = 2 * (quota : ℝ) := by
    dsimp only [α]; field_simp [hNp_R.ne']
  have hs0_2K : s₀_step ≤ 2 * K_real := by
    have : K_real / L_p ^ 2 ≤ K_real := div_le_self hKp.le (one_le_pow₀ hL1)
    linarith
  have hcrude : 16 * ((B : ℝ) + 2 * s₀_step) / Wold ≤ ε / 4 :=
    crude_of_Wold_ge K_real (B : ℝ) s₀_step Wold hK hB_le hs0_2K hWold_ge
  have hcap0 : 0 ≤ cap_in := by dsimp only [cap_in]; positivity
  have hcap_le_canon : cap_in ≤ canonCap K_real L_p j := by
    dsimp only [cap_in, canonCap]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hT34 := auto_prob_T3_T4 K_real L_p cap_in j hK hL hj hj_ub hcap0 hcap_le_canon
  have hL4_huge : (2.4e9 : ℝ) ≤ 32 * L_p ^ 4 := by
    have : ((2 : ℝ) ^ 20) ^ 4 ≤ L_p ^ 4 := pow_le_pow_left₀ (by positivity) hL 4
    nlinarith [show (2.4e9 : ℝ) ≤ 32 * ((2 : ℝ) ^ 20) ^ 4 by norm_num]
  have hT1 : 24 * (win.N : ℝ) ≤ (quota : ℝ) ^ 2 := by
    dsimp only [quota]; nlinarith
  have hT2 : 24 * (win.N : ℝ) ≤ (ε * (quota : ℝ)) ^ 2 := by
    dsimp only [ε, quota]
    have : (1e-4 * (poolSize K_real L_p j : ℝ)) ^ 2 = 1e-8 * (poolSize K_real L_p j : ℝ) ^ 2 := by ring
    rw [this]; nlinarith
  have hT6_all : ∀ T ∈ Icc quota (2 * quota),
      Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) ≤ (Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2) := by
    intro T hT
    have hqT : (quota : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_Icc.1 hT).1
    have hTp : (0 : ℝ) < (T : ℝ) := by linarith
    have hbm_p : (0 : ℝ) < (b_mult : ℝ) := by exact_mod_cast canonBMult_pos (2 * quota)
    have hrew : (Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2) =
        (1e-3 : ℝ) ^ 2 * (T : ℝ) ^ 3 / (2 * L_p ^ 2 * K_real ^ 2 * (b_mult : ℝ) ^ 2) := by
      dsimp only [Δ_pair]
      field_simp [hLp.ne', hKp.ne', hTp.ne', hbm_p.ne']
    rw [hrew]
    refine hT6.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqT 3) (by norm_num)
  have hT8 : 6 * (win.N : ℝ) * (B : ℝ) ^ 2 ≤ Δw ^ 2 := by
    dsimp only [Δw]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hT9 : 6 * (win.N : ℝ) ≤ Δr ^ 2 := by
    dsimp only [Δr]; rw [Real.sq_sqrt (by positivity)]
  have hprob :
      let M_pref := 2 * quota
      let η_emp :=
        (∑ c ∈ Icc b₀ bmax, (M_pref.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap_in) ^ (15 * c)) +
        (M_pref.choose (b_mult + 1) : ℝ) * cap_in ^ b_mult +
        (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) +
        (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) +
        (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)))
      Real.exp (-(quota : ℝ) ^ 2 / (8 * (win.N : ℝ))) +
      Real.exp (-(ε * (quota : ℝ) / 2) ^ 2 / (2 * (win.N : ℝ))) +
      (η_emp + (Real.exp (-Δw ^ 2 / (2 * (win.N : ℝ) * (B : ℝ) ^ 2)) +
        Real.exp (-Δr ^ 2 / (2 * (win.N : ℝ))))) < 1 := by
    dsimp only
    have hηp : 0 < η_freq := Real.rpow_pos_of_pos (by linarith) _
    have hcard_pref : ((Icc quota (2 * quota)).card : ℝ) ≤ 2 * (quota : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show 2 * quota + 1 - quota ≤ 2 * quota by omega)
    have hp1 : Real.exp (-(quota : ℝ) ^ 2 / (8 * (win.N : ℝ))) ≤ 1 / 10 :=
      (Real.exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; linarith)).trans exp_neg_three_le_tenth
    have hp2 : Real.exp (-(ε * (quota : ℝ) / 2) ^ 2 / (2 * (win.N : ℝ))) ≤ 1 / 10 := by
      refine (Real.exp_le_exp.2 ?_).trans exp_neg_three_le_tenth
      rw [div_le_iff₀ (by positivity)]
      have hq4 : (ε * (quota : ℝ) / 2) ^ 2 = (ε * (quota : ℝ)) ^ 2 / 4 := by ring
      have hT2' : 24 * (win.N : ℝ) ≤ (ε * (quota : ℝ)) ^ 2 := hT2
      nlinarith [hq4, hT2']
    have hp3 := occupancy_sum_le_tenth (2 * quota) b₀ bmax cap_in (canonB0_ge_one K_real L_p) hcap0 hT34.1
    have hp4 := multiplicity_le_tenth (2 * quota) b_mult cap_in hcap0 hT34.2
      (canonBMult_ge_ten (2 * quota)) (canonBMult_log (2 * quota))
    have hp5 : (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) ≤ 1 / 10 := by
      have hterm : ∀ T ∈ Icc quota (2 * quota),
          (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq ≤ 4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1)) := by
        intro T hT
        have hqT : (quota : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_Icc.1 hT).1
        have harg : -((T : ℝ) * δ ^ 2 / 8) ≤ -Real.log (80 * (quota : ℝ) / η_freq + 1) := by
          have : (quota : ℝ) * δ ^ 2 / 8 ≤ (T : ℝ) * δ ^ 2 / 8 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqT (sq_nonneg δ)) (by norm_num)
          dsimp only [δ, η_freq] at this ⊢
          linarith [hT5]
        have hexp_le : Real.exp (-(T : ℝ) * δ ^ 2 / 8) ≤ 1 / (80 * (quota : ℝ) / η_freq + 1) := by
          calc
            Real.exp (-(T : ℝ) * δ ^ 2 / 8) = Real.exp (-((T : ℝ) * δ ^ 2 / 8)) := by congr 1; ring
            _ ≤ Real.exp (-Real.log (80 * (quota : ℝ) / η_freq + 1)) := Real.exp_le_exp.2 harg
            _ = 1 / (80 * (quota : ℝ) / η_freq + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        calc
          (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq
            ≤ (4 * (1 / (80 * (quota : ℝ) / η_freq + 1))) / η_freq :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hηp.le
          _ = 4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1)) := by field_simp [hηp.ne']
      calc
        (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq)
          ≤ ((Icc quota (2 * quota)).card : ℝ) * (4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1))) := by
            refine (sum_le_sum hterm).trans_eq ?_; rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (quota : ℝ)) * (4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1))) :=
            mul_le_mul_of_nonneg_right hcard_pref (by positivity)
        _ ≤ 1 / 10 := by
            have hden : 0 < η_freq * (80 * (quota : ℝ) / η_freq + 1) := by positivity
            have hrew : η_freq * (80 * (quota : ℝ) / η_freq + 1) = 80 * (quota : ℝ) + η_freq := by field_simp [hηp.ne']
            rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]; linarith
    have hp6 : (∑ T ∈ Icc quota (2 * quota),
        (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) ≤ 1 / 10 := by
      have hterm : ∀ T ∈ Icc quota (2 * quota),
          (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
            (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
        intro T hT
        have harg : -((Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
            -Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by linarith [hT6_all T hT]
        have hexp_le : Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
            1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
          calc
            Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))
              = Real.exp (-((Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) := by congr 1; ring
            _ ≤ Real.exp (-Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := Real.exp_le_exp.2 harg
            _ = 1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        calc
          (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))
            ≤ (V.card : ℝ) * (1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
          _ = (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by ring
      calc
        _ ≤ ((Icc quota (2 * quota)).card : ℝ) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := by
            refine (sum_le_sum hterm).trans_eq ?_; rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (quota : ℝ)) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcard_pref (by positivity)
        _ ≤ 1 / 10 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hp7 : (∑ T ∈ Icc quota (2 * quota),
        (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))) ≤ 1 / 10 := by
      have hterm : ∀ T ∈ Icc quota (2 * quota),
          (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
            (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
        intro T hT
        have hqT : (quota : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_Icc.1 hT).1
        have harg : -((T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
            -Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
          have : (quota : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2) ≤ (T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqT (sq_nonneg δ_merge)) (by positivity)
          linarith
        have hexp_le : Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
            1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
          calc
            Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))
              = Real.exp (-((T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))) := by congr 1; ring
            _ ≤ Real.exp (-Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := Real.exp_le_exp.2 harg
            _ = 1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        calc
          (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))
            ≤ (V.card : ℝ) * (1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
          _ = (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by ring
      calc
        _ ≤ ((Icc quota (2 * quota)).card : ℝ) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := by
            refine (sum_le_sum hterm).trans_eq ?_; rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (quota : ℝ)) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcard_pref (by positivity)
        _ ≤ 1 / 10 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hp8 : Real.exp (-Δw ^ 2 / (2 * (win.N : ℝ) * (B : ℝ) ^ 2)) ≤ 1 / 10 :=
      (Real.exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; linarith)).trans exp_neg_three_le_tenth
    have hp9 : Real.exp (-Δr ^ 2 / (2 * (win.N : ℝ))) ≤ 1 / 10 :=
      (Real.exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; linarith)).trans exp_neg_three_le_tenth
    linarith
  have hn_pos : 0 < n_real := by linarith
  obtain ⟨act_step, r, posSet, R_ord, hcard, hle_2q, heps_1e4, hδ_eq, hs_eq, hη_eq,
    ⟨hR_nn, _, hR_route⟩, heps_ord, ⟨hpos_card, hpos_mem, hact_iff_cut⟩,
    ⟨x_out, hxout_eq, hxout_mid⟩, hM_mid, hsample_range, hocc, hout_atom, hpair_V, hmerge_V, hsample_supp⟩ :=
    adaptive_step_exists_full valid s win.gate win.hg win.N win.cut quota hcut win.hgate
      hquota_pos win.hN p_law q_law xp yq hxp_eq hyq_eq D M hM hcost hxp hyq
      16 Wold s₀_step (by norm_num) hWold_pos hs0_nn hsmall₁ hsmall₂ B hfee
      α ε Δw Δr hα0 hα1 hα_eq (by dsimp only [ε]; norm_num) (by dsimp only [ε]; norm_num)
      (by dsimp only [Δw]; positivity) (by dsimp only [Δr]; positivity)
      hcrude cap_in hcap0 hcap_in ζ_law D_old δ_merge hD_old_pos hδ_merge hD_old
      b₀ bmax b_mult V δ s_cut η_freq
      (by dsimp only [δ]; positivity) (by dsimp only [s_cut]; positivity) (by dsimp only [η_freq]; positivity)
      Δ_pair (fun T _ => by dsimp only [Δ_pair]; positivity) hprob
  let s_mid := replayPrefix valid s act_step win.cut hcut
  have hwarm_bound : (pos + win.cut) + win.warm ≤ n := by omega
  obtain ⟨G_w, hGw_loss, hGw_card⟩ := hwarm
  have hM_2M := actual_sparse_warmup valid s_mid (fun _ => none) win.warm D M hwarm_bound G_w
    hGw_loss (fun _ _ _ => rfl) hM_mid hGw_card
  let act_win := appendAct win.cut act_step (fun _ => none)
  have happ_val := replayPrefix_append_val valid s act_step (fun _ => none) win.cut win.warm
    hcut hwarm_bound hcut_warm
  let s_next := replayPrefix valid s act_win (win.cut + win.warm) hcut_warm
  have hs_sub : s.val ⊆ s_next.val := replayPrefix_subset valid s act_win (win.cut + win.warm) hcut_warm
  have hmid_sub_next : s_mid.val ⊆ s_next.val := by
    rw [← happ_val]
    exact replayPrefix_subset valid s_mid (fun _ => none) win.warm hwarm_bound
  have hM_next : D ≤ (s_next.val.filter fun a => 2 * M ≤ a).card := by
    rw [← happ_val]; exact hM_2M
  have hR_route_full : R_ord ≤ ∑ k ∈ (range (win.cut + win.warm)).filter (fun k => act_win k = none),
      routeOrdinaryLoss valid s act_win k := by
    have hsplit := routeOrdinaryLoss_append_split valid s s_mid act_step (fun _ => none) win.cut win.warm
      rfl hcut hcut_warm rfl
    have hwarm_nn : 0 ≤ ∑ k ∈ (range win.warm).filter (fun _ : ℕ => (none : Option (ℕ × ℕ)) = none),
        routeOrdinaryLoss valid s_mid (fun _ => none) k :=
      sum_nonneg (fun k _ => routeOrdinaryLoss_nonneg valid s_mid (fun _ => none) k)
    dsimp only [act_win]
    linarith
  have hact_iff_full : ∀ k < win.cut + win.warm, (act_win k).isSome = true ↔ pos + k ∈ posSet := by
    intro k hk
    dsimp only [act_win, appendAct]
    by_cases hlt : k < win.cut
    · simp only [hlt, ↓reduceIte]
      exact hact_iff_cut k hlt
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h; simp at h
      · intro hmem
        obtain ⟨i, hi, heq⟩ := hpos_mem (pos + k) hmem
        have : win.gate i < win.cut := win.hgate i hi
        omega
  have hpair_slack := auto_pair_slack K_real L_p quota hK hL1 hKL2 hq_ge
  have hpair_all : ∀ z : ℤ, OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
      (fun ab => r.sample ab.1 + r.sample ab.2) z ≤ canonCap K_real L_p j := by
    intro z
    by_cases hz : z ∈ V
    · have h1 := hpair_V z hz
      have hqT : (quota : ℝ) ≤ (r.T : ℝ) := by
        have : quota ≤ r.T := by rw [r.length_eq, hcard]; omega
        exact_mod_cast this
      have hTp : (0 : ℝ) < (r.T : ℝ) := by linarith
      have h2 : (2 * Δ_pair r.T + (b_mult : ℝ)) / (r.T : ℝ) ^ 2 ≤ 0.003 / (L_p * K_real) := by
        dsimp only [Δ_pair, b_mult]
        have hrew : (2 * ((1e-3 : ℝ) * (r.T : ℝ) ^ 2 / (L_p * K_real)) + (canonBMult (2 * quota) : ℝ)) / (r.T : ℝ) ^ 2 =
            0.002 / (L_p * K_real) + (canonBMult (2 * quota) : ℝ) / (r.T : ℝ) ^ 2 := by
          have hT2ne : (r.T : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hTp.ne'
          rw [add_div]
          congr 1
          have hnum : 2 * ((1e-3 : ℝ) * (r.T : ℝ) ^ 2 / (L_p * K_real)) = (0.002 / (L_p * K_real)) * (r.T : ℝ) ^ 2 := by ring
          rw [hnum, mul_div_cancel_right₀ _ hT2ne]
        rw [hrew]
        have hbm_div : (canonBMult (2 * quota) : ℝ) / (r.T : ℝ) ^ 2 ≤ 0.001 / (L_p * K_real) := by
          have hle_q : (canonBMult (2 * quota) : ℝ) / (r.T : ℝ) ^ 2 ≤ (canonBMult (2 * quota) : ℝ) / (quota : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) hqT 2)
          refine hle_q.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hsum003 : 0.002 / (L_p * K_real) + 0.001 / (L_p * K_real) = 0.003 / (L_p * K_real) := by ring
        linarith [hbm_div, hsum003]
      unfold canonCap
      dsimp only [cap_in] at h1
      have hcap_sum : 2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real) + 0.003 / (L_p * K_real) =
          (2 * (1.01 : ℝ) ^ (j - 1) + 0.003) / (L_p * K_real) := by ring
      linarith [h1, h2, hcap_sum]
    · have hsupp_mem : ∀ i : Fin r.T, r.sample i ∈ lawSupport (p_law.combine q_law) := by
        intro i
        obtain ⟨ab, hab⟩ := hsample_supp i
        exact mem_image.2 ⟨ab, mem_univ _, hab.symm⟩
      have hzero : OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
          (fun ab => r.sample ab.1 + r.sample ab.2) z = 0 :=
        pair_atom_zero_outside r hsupp_mem hz
      rw [hzero]
      exact canonCap_nonneg K_real L_p j hKp.le hLp.le
  have hout_selfconv : ∀ z : ℤ, OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z ≤
      2 * (1.01 : ℝ) ^ j / (L_p * K_real) := by
    have hB : 2 ≤ 2 * (1.01 : ℝ) ^ (j - 1) := by
      have : (1 : ℝ) ≤ (1.01 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hstep := retained_out_selfconv_bound r (2 * (1.01 : ℝ) ^ (j - 1)) (L_p * K_real)
      hB (mul_pos hLp hKp) heps_1e4 hpair_all
    have hpow : 1.01 * (2 * (1.01 : ℝ) ^ (j - 1)) = 2 * (1.01 : ℝ) ^ j := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Nat.succ_sub_one, pow_succ]; ring
    intro z
    have hz := hstep z
    rwa [hpow] at hz
  have hmerge_all : ∀ z : ℤ, OriginalOuter.atom (r.out.combine ζ_law).w (r.out.combine ζ_law).x z ≤
      (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real) + δ_merge) := by
    intro z
    by_cases hz : z ∈ V
    · exact hmerge_V z hz
    · have hsupp_mem : ∀ i : Fin r.T, r.sample i ∈ lawSupport (p_law.combine q_law) := by
        intro i
        obtain ⟨ab, hab⟩ := hsample_supp i
        exact mem_image.2 ⟨ab, mem_univ _, hab.symm⟩
      have hzero : OriginalOuter.atom (r.out.combine ζ_law).w (r.out.combine ζ_law).x z = 0 :=
        merge_atom_zero_outside r hsupp_mem hz
      rw [hzero]; positivity
  have hout_small : ∀ U : Finset ℤ, U.card < D →
      setMass r.out.w r.out.x U ≤ 16 * ((U.card : ℝ) + (canonB0 K_real L_p : ℝ)) / (quota : ℝ) := by
    intro U hU
    rw [retained_out_set_mass]
    have hU_bmax : U.card ≤ bmax := (le_of_lt hU).trans ((le_max_left D _).trans (le_max_right b₀ _))
    have hm := all_small_sets_retained r.S r.pos r.sample b₀ bmax (le_max_left _ _) hocc U hU_bmax
    simpa [hcard] using hm
  have heps_row : r.eps ≤
      102400 * ((j : ℝ) ^ 2 * K_real / (thetaLevel K_real L_p Wold j * L_p * Wold)) *
        (R_ord / K_real ^ 2) +
      386 * (1 / L_p ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
    have hα_div : α / (quota : ℝ) = 2 / (win.N : ℝ) := by
      rw [div_eq_div_iff (by positivity) hNp_R.ne']; linarith
    have hΔw_term : 16 * α / Wold * (2 * Δw) / (quota : ℝ) ≤ 256 / L_p ^ 2 := by
      have hrew : 16 * α / Wold * (2 * Δw) / (quota : ℝ) =
          64 * Real.sqrt 6 * (B : ℝ) / (Wold * Real.sqrt (win.N : ℝ)) := by
        calc
          16 * α / Wold * (2 * Δw) / (quota : ℝ)
            = 32 * (α / (quota : ℝ)) * Δw / Wold := by ring
          _ = 32 * (2 / (win.N : ℝ)) * (Real.sqrt (6 * (win.N : ℝ)) * (B : ℝ)) / Wold := by
              rw [hα_div]
          _ = 64 * (Real.sqrt 6 * Real.sqrt (win.N : ℝ)) * (B : ℝ) / (Wold * (win.N : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num)]; ring
          _ = 64 * Real.sqrt 6 * (B : ℝ) / (Wold * Real.sqrt (win.N : ℝ)) := by
              have hsNp : 0 < Real.sqrt (win.N : ℝ) := Real.sqrt_pos.2 hNp_R
              rw [div_eq_div_iff (by positivity) (by positivity)]
              have hsqN : Real.sqrt (win.N : ℝ) * Real.sqrt (win.N : ℝ) = (win.N : ℝ) :=
                Real.mul_self_sqrt hNp_R.le
              calc 64 * (Real.sqrt 6 * Real.sqrt (win.N : ℝ)) * (B : ℝ) * (Wold * Real.sqrt (win.N : ℝ))
                  = 64 * Real.sqrt 6 * (B : ℝ) * Wold * (Real.sqrt (win.N : ℝ) * Real.sqrt (win.N : ℝ)) := by ring
                _ = 64 * Real.sqrt 6 * (B : ℝ) * (Wold * (win.N : ℝ)) := by rw [hsqN]; ring
      rw [hrew]
      have hsq6 : Real.sqrt 6 ≤ 3 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hsqN_ge : 256 * L_p ^ 2 ≤ Real.sqrt (win.N : ℝ) := by
        have hsq : (256 * L_p ^ 2) ^ 2 ≤ (win.N : ℝ) := by
          have : (256 * L_p ^ 2) ^ 2 = (2 : ℝ) ^ 16 * L_p ^ 4 := by ring
          linarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at hrt
      have hW_ge_K : K_real ≤ Wold := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 64 * Real.sqrt 6 * (B : ℝ) * L_p ^ 2 ≤ 64 * 3 * (128 * K_real) * L_p ^ 2 := by
        have := mul_le_mul hsq6 hB_le hB_pos.le (by norm_num)
        nlinarith
      have h2 : 256 * (K_real * (256 * L_p ^ 2)) ≤ 256 * (Wold * Real.sqrt (win.N : ℝ)) := by
        have := mul_le_mul hW_ge_K hsqN_ge (by positivity) hWold_pos.le
        linarith
      have h12 : 64 * 3 * (128 * K_real) * L_p ^ 2 ≤ 256 * (K_real * (256 * L_p ^ 2)) := by
        have hKL_nn : 0 ≤ K_real * L_p ^ 2 := by positivity
        nlinarith
      linarith [h1, h2, h12]
    have hs0_term : 16 * α / Wold * ((win.N : ℝ) * (2 * s₀_step)) / (quota : ℝ) ≤ 128 / L_p ^ 2 := by
      have hrew : 16 * α / Wold * ((win.N : ℝ) * (2 * s₀_step)) / (quota : ℝ) = 64 * s₀_step / Wold := by
        calc
          16 * α / Wold * ((win.N : ℝ) * (2 * s₀_step)) / (quota : ℝ)
            = 32 * ((α * (win.N : ℝ)) / (quota : ℝ)) * s₀_step / Wold := by ring
          _ = 32 * ((2 * (quota : ℝ)) / (quota : ℝ)) * s₀_step / Wold := by rw [hα_eq]
          _ = 64 * s₀_step / Wold := by field_simp [(show (0 : ℝ) < (quota : ℝ) by linarith).ne']; ring
      rw [hrew]
      have hW_ge_K : K_real ≤ Wold := by linarith
      have h1 : 64 * s₀_step / Wold ≤ 64 * (2 * (K_real / L_p ^ 2)) / K_real :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs0_le (by norm_num)) hWold_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hKp hW_ge_K)
      have h2 : 64 * (2 * (K_real / L_p ^ 2)) / K_real = 128 / L_p ^ 2 := by
        field_simp [hKp.ne', hLp.ne']; ring
      linarith
    have hΔr_term : Δr / (quota : ℝ) ≤ 2 / L_p ^ 2 := by
      dsimp only [Δr]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (Real.sqrt (6 * (win.N : ℝ)) * L_p ^ 2) ^ 2 ≤ (2 * (quota : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h6 : 6 * (win.N : ℝ) * (L_p ^ 2) ^ 2 = (6 / 32 : ℝ) * (32 * L_p ^ 4 * (win.N : ℝ)) := by ring
        have h4 : (2 * (quota : ℝ)) ^ 2 = 4 * (poolSize K_real L_p j : ℝ) ^ 2 := by dsimp only [quota]; ring
        rw [h6, h4]
        have hnn : 0 ≤ (poolSize K_real L_p j : ℝ) ^ 2 := sq_nonneg _
        linarith [hN_ub]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
    exact rejection_eps_to_row_form r.eps K_real L_p Wold n_real (thetaLevel K_real L_p Wold j)
      R_ord α Δw Δr s₀_step win.N quota j hK hL1 hWold_pos (by linarith)
      (thetaLevel_pos K_real L_p Wold j hLp) hR_nn win.hN hquota_ge1 hj hα_eq hN_theta
      hΔw_term hs0_term hΔr_term heps_ord
  refine ⟨act_win, r, posSet, R_ord, hs_sub, hM_next,
    ⟨hcard, (Fintype.card_coe r.S).trans hcard, hle_2q, heps_1e4⟩,
    ⟨hR_nn, hR_route_full⟩,
    ⟨hpos_card, hpos_mem, hact_iff_full⟩,
    ⟨x_out, hxout_eq, fun a => ⟨hmid_sub_next (hxout_mid a).1, (hxout_mid a).2.1, (hxout_mid a).2.2⟩⟩,
    hocc, hout_small, hout_atom, hpair_all, hout_selfconv, hmerge_all, ?_⟩
  intro h hh96
  have hrf := r.row_frequency h n_real hn hh96 hδ_eq hs_eq (by rw [hη_eq])
  exact ⟨hrf.1, hrf.2, heps_row⟩

end
end MultiplicationBudget.RollingFourier
