module

public import RollingFourier.WindowConstruction
public import RollingFourier.SecondTermFourier

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory Filter Real
open ReverseBounds StableProfiles CostFlatness CostTransport CostWindows
open ActivationBudget CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section

/-- `ReverseBounds.level n = ActivationBudget.logTwo n`. -/
lemma level_eq_logTwo (n : ℕ) : ReverseBounds.level n = ActivationBudget.logTwo (n : ℝ) := by
  unfold ReverseBounds.level ActivationBudget.logTwo Real.logb
  rfl

/-- `CostWindows.cover P P.s = ActivationBudget.pointCover (P.s.image (fun i => (P.g i).z))`. -/
lemma cover_eq_pointCover (P : Sample) :
    CostWindows.cover P P.s = ActivationBudget.pointCover (P.s.image (fun i => (P.g i).z)) := by
  ext t
  simp only [CostWindows.cover, ActivationBudget.pointCover, Set.mem_iUnion, exists_prop,
    Finset.mem_image, StableProfiles.Row.y, level_eq_logTwo]
  constructor
  · rintro ⟨i, hi, ht⟩
    exact ⟨(P.g i).z, ⟨i, hi, rfl⟩, ht⟩
  · rintro ⟨z, ⟨i, hi, rfl⟩, ht⟩
    exact ⟨i, hi, ht⟩

/-- Given a finite set `S : Finset ℕ` containing at least `D` positive elements (`1 ≤ D`),
the `D`-th largest positive element `m` satisfies `0 < m`, `(highRows S m).card < D`,
and `D ≤ (S.filter (fun z => m ≤ z)).card`. -/
theorem exists_dth_largest_pos (S : Finset ℕ) (D : ℕ) (hD : 1 ≤ D)
    (hcard : D ≤ (S.filter (0 < ·)).card) :
    ∃ m : ℕ, 0 < m ∧ (highRows S m).card < D ∧ D ≤ (S.filter (fun z => m ≤ z)).card := by
  set Spos := S.filter (0 < ·)
  have hidx : Spos.card - D < Spos.card := by omega
  let m : ℕ := Spos.orderEmbOfFin rfl ⟨Spos.card - D, hidx⟩
  have hm_mem : m ∈ Spos := Spos.orderEmbOfFin_mem rfl ⟨Spos.card - D, hidx⟩
  have hm_pos : 0 < m := (mem_filter.1 hm_mem).2
  refine ⟨m, hm_pos, ?_, ?_⟩
  · -- (highRows S m).card < D
    have hsub : highRows S m ⊆
        (univ.filter (fun j : Fin Spos.card => Spos.card - D < j.val)).image (Spos.orderEmbOfFin rfl) := by
      intro x hx
      obtain ⟨hxS, hxm⟩ := mem_filter.1 hx
      have hxpos : x ∈ Spos := mem_filter.2 ⟨hxS, lt_trans hm_pos hxm⟩
      have hx_rng : x ∈ Set.range (Spos.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin Spos rfl]; exact hxpos
      obtain ⟨j, rfl⟩ := hx_rng
      refine mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hle
      have hjle : j ≤ ⟨Spos.card - D, hidx⟩ := by show j.val ≤ Spos.card - D; omega
      have hmx : Spos.orderEmbOfFin rfl j ≤ m := (Spos.orderEmbOfFin rfl).monotone hjle
      omega
    have hcard_le : (highRows S m).card ≤
        (univ.filter (fun j : Fin Spos.card => Spos.card - D < j.val)).card :=
      (Finset.card_le_card hsub).trans (card_image_of_injective _ (Spos.orderEmbOfFin rfl).injective).le
    have hcount : (univ.filter (fun j : Fin Spos.card => Spos.card - D < j.val)).card = D - 1 := by
      have himg : univ.filter (fun j : Fin Spos.card => Spos.card - D < j.val) =
          (range (D - 1)).attach.image
            (fun k => ⟨Spos.card - D + 1 + k.val, by have := mem_range.1 k.property; omega⟩) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
        constructor
        · intro hj
          refine ⟨j.val - (Spos.card - D + 1), by omega, ?_⟩
          apply Fin.ext; dsimp only; omega
        · rintro ⟨k, hk, hkj⟩
          have : j.val = Spos.card - D + 1 + k := congrArg Fin.val hkj.symm
          omega
      rw [himg, card_image_of_injective]
      · rw [card_attach, card_range]
      · intro a b hab
        have hv : Spos.card - D + 1 + a.val = Spos.card - D + 1 + b.val := congrArg Fin.val hab
        exact Subtype.ext (by omega)
    omega
  · -- D ≤ (S.filter (fun z => m ≤ z)).card
    have hsub : (univ.filter (fun j : Fin Spos.card => Spos.card - D ≤ j.val)).image (Spos.orderEmbOfFin rfl) ⊆
        S.filter (fun z => m ≤ z) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have hjge : Spos.card - D ≤ j.val := (mem_filter.1 hj).2
      have hmemS : Spos.orderEmbOfFin rfl j ∈ S := (mem_filter.1 (Spos.orderEmbOfFin_mem rfl j)).1
      have hge_m : m ≤ Spos.orderEmbOfFin rfl j :=
        (Spos.orderEmbOfFin rfl).monotone (show (⟨Spos.card - D, hidx⟩ : Fin Spos.card) ≤ j by exact hjge)
      exact mem_filter.2 ⟨hmemS, hge_m⟩
    have hcount : (univ.filter (fun j : Fin Spos.card => Spos.card - D ≤ j.val)).card = D := by
      have himg : univ.filter (fun j : Fin Spos.card => Spos.card - D ≤ j.val) =
          (range D).attach.image
            (fun k => ⟨Spos.card - D + k.val, by have := mem_range.1 k.property; omega⟩) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
        constructor
        · intro hj
          refine ⟨j.val - (Spos.card - D), by omega, ?_⟩
          apply Fin.ext; dsimp only; omega
        · rintro ⟨k, hk, hkj⟩
          have : j.val = Spos.card - D + k := congrArg Fin.val hkj.symm
          omega
      rw [himg, card_image_of_injective]
      · rw [card_attach, card_range]
      · intro a b hab
        have hv : Spos.card - D + a.val = Spos.card - D + b.val := congrArg Fin.val hab
        exact Subtype.ext (by omega)
    rw [← hcount, ← card_image_of_injective _ (Spos.orderEmbOfFin rfl).injective]
    exact Finset.card_le_card hsub

/-- Deficient-window self-payment (`SECOND-TERM.md` §3, eq. (7)–(9)):
if a chronological available window `W ⊆ availGates P K_real i_start i_end` at scale `Z ≥ Z₀`
is deficient at threshold `θ ≥ Z^(-1/12)` (`θ ≤ 2`), then `Z^(3/10) < s + R + Q + b`. -/
theorem deficient_window_self_payment {K : Type} [Field K] [CharZero K]
    (P : Route K) (P_sample : Sample)
    (i_start i_end m_start m_end D : ℕ) (W : Finset ℕ)
    (K_real θ Z s R Q b C_omit : ℝ)
    (hK : 1 ≤ K_real)
    (hD_le : (D : ℝ) ≤ 128 * K_real + 2)
    (hC_omit : 1 ≤ C_omit)
    (hZ_large : (2 : ℝ) ^ (400 : ℕ) ≤ Z ∧ (32 * C_omit + 1000) ^ (20 : ℕ) ≤ Z)
    (hθ_lb : Z ^ (-1 / 12 : ℝ) ≤ θ) (hθ_ub : θ ≤ 2)
    (hs0 : 0 ≤ s) (hR0 : 0 ≤ R) (hQ0 : 0 ≤ Q) (hb0 : 0 ≤ b)
    (hW_size : Z * K_real / (1152 * (logTwo Z) ^ 2) ≤ (W.card : ℝ))
    (hW_sub : CostWindows.window P_sample.s i_start i_end ⊆ W)
    (hW_omit : ((W \ CostWindows.window P_sample.s i_start i_end).card : ℝ) ≤
      C_omit * K_real * (b + s + Z ^ (1 / 20 : ℝ) + 1))
    (hlower : Barrier P_sample i_start m_start D)
    (hupper : Barrier P_sample i_end m_end D)
    (hc_ge : ∀ k ∈ P_sample.s, P_sample.c k ≤ (P.loss ⊤ k : ℝ))
    (hamount : CostWindows.amount P_sample P_sample.s (CostWindows.cover P_sample P_sample.s) K_real ≤
      Q * K_real ^ 2)
    (hsurcharge : CostWindows.surcharge P_sample (fun k => (P.loss ⊤ k : ℝ)) ≤ R * K_real ^ 2)
    (hdef : isDeficient P W K_real θ) :
    Z ^ (3 / 10 : ℝ) < s + R + Q + b := by
  by_contra hle
  push Not at hle
  have hZ_2_400 : (2 : ℝ) ^ (400 : ℕ) ≤ Z := hZ_large.1
  have hZ_C : (32 * C_omit + 1000) ^ (20 : ℕ) ≤ Z := hZ_large.2
  have hZ_ge10 : (10 : ℝ) ≤ Z :=
    (show (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ 400)).trans hZ_2_400)
  have hZ_pos : 0 < Z := by linarith only [hZ_ge10]
  have hZ_ge1 : 1 ≤ Z := by linarith only [hZ_ge10]
  have hθ_pos : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hZ_pos _) hθ_lb
  have hK_pos : 0 < K_real := by linarith only [hK]
  -- Useful fractional powers of Z
  have hZ_1_20 : (2 : ℝ) ^ (20 : ℕ) ≤ Z ^ (1 / 20 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hZ_2_400 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h20 : ((400 : ℕ) : ℝ) * (1 / 20 : ℝ) = ((20 : ℕ) : ℝ) := by norm_num
    rw [h20, Real.rpow_natCast] at h1
    exact h1
  have hZ_1_20_C : 32 * C_omit + 1000 ≤ Z ^ (1 / 20 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hZ_C (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have h1' : ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
    rw [h1', Real.rpow_one] at h1
    exact h1
  -- logTwo Z ≤ 40 * Z^(1/20)
  have hlogZ_le : logTwo Z ≤ 40 * Z ^ (1 / 20 : ℝ) := by
    have ⟨hl1, _⟩ := log2_bounds
    have h1 := logTwo_le_rpow Z (1 / 20) hZ_pos (by norm_num)
    have h2 : (1 / 40 : ℝ) ≤ (1 / 20 : ℝ) * Real.log 2 := by linarith only [hl1]
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h2, Real.rpow_pos_of_pos hZ_pos (1 / 20 : ℝ)]
  have hlogZ_nonneg : 0 ≤ logTwo Z := by
    unfold logTwo
    exact div_nonneg (Real.log_nonneg hZ_ge1) (Real.log_nonneg (by norm_num))
  have hlogZ2_le : (logTwo Z) ^ 2 ≤ 1600 * Z ^ (1 / 10 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlogZ_nonneg hlogZ_le 2
    rw [mul_pow, ← Real.rpow_natCast (Z ^ (1 / 20 : ℝ)), ← Real.rpow_mul hZ_pos.le] at h1
    have h40 : (40 : ℝ) ^ 2 = 1600 := by norm_num
    have h10 : (1 / 20 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 10 := by norm_num
    rwa [h40, h10] at h1
  -- Lower bound on W.card: Z^(9/10) * K / (1152 * 1600) ≤ W.card
  have hW_lb : Z ^ (9 / 10 : ℝ) * K_real / (1152 * 1600) ≤ (W.card : ℝ) := by
    refine le_trans ?_ hW_size
    have hpos_den : 0 < 1152 * (logTwo Z) ^ 2 := by
      have hlogZ_pos : 0 < logTwo Z := by
        unfold logTwo
        exact div_pos (Real.log_pos (by linarith only [hZ_ge10])) (Real.log_pos (by norm_num))
      positivity
    rw [div_le_div_iff₀ (by norm_num) hpos_den]
    have hmul : Z ^ (9 / 10 : ℝ) * Z ^ (1 / 10 : ℝ) = Z := by
      rw [← Real.rpow_add hZ_pos]; norm_num
    calc Z ^ (9 / 10 : ℝ) * K_real * (1152 * (logTwo Z) ^ 2)
        ≤ Z ^ (9 / 10 : ℝ) * K_real * (1152 * (1600 * Z ^ (1 / 10 : ℝ))) := by gcongr
      _ = (Z ^ (9 / 10 : ℝ) * Z ^ (1 / 10 : ℝ)) * K_real * (1152 * 1600) := by ring
      _ = Z * K_real * (1152 * 1600) := by rw [hmul]
  -- 1. Check `many`: 3 * W.card + 8 * D ≤ 4 * (window P_sample.s i_start i_end).card
  -- Equivalently: 4 * (W \ window).card + 8 * D ≤ W.card
  have hmany : 3 * W.card + 8 * D ≤ 4 * (CostWindows.window P_sample.s i_start i_end).card := by
    have hsplit : (W \ CostWindows.window P_sample.s i_start i_end).card +
        (CostWindows.window P_sample.s i_start i_end).card = W.card :=
      card_sdiff_add_card_eq_card hW_sub
    have h4R : 4 * ((W \ CostWindows.window P_sample.s i_start i_end).card : ℝ) + 8 * (D : ℝ) ≤
        (W.card : ℝ) := by
      have hZ_3_10_ge : 1 ≤ Z ^ (3 / 10 : ℝ) := Real.one_le_rpow hZ_ge1 (by norm_num)
      have hZ_1_20_le : Z ^ (1 / 20 : ℝ) ≤ Z ^ (3 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
      have hsum_le : b + s + Z ^ (1 / 20 : ℝ) + 1 ≤ 3 * Z ^ (3 / 10 : ℝ) := by
        linarith only [hle, hR0, hQ0, hZ_1_20_le, hZ_3_10_ge]
      have h8D : 8 * (D : ℝ) ≤ 1040 * K_real := by linarith only [hD_le, hK]
      have h4omit : 4 * ((W \ CostWindows.window P_sample.s i_start i_end).card : ℝ) ≤
          12 * C_omit * K_real * Z ^ (3 / 10 : ℝ) := by
        have h1 : 4 * (C_omit * K_real * (b + s + Z ^ (1 / 20 : ℝ) + 1)) ≤
            4 * (C_omit * K_real * (3 * Z ^ (3 / 10 : ℝ))) := by gcongr
        linarith only [hW_omit, h1]
      have hbig : (12 * C_omit + 1040) * (1152 * 1600) ≤ Z ^ (6 / 10 : ℝ) := by
        have h1 : Z ^ (6 / 10 : ℝ) = Z ^ (1 / 20 : ℝ) * Z ^ (11 / 20 : ℝ) := by
          rw [← Real.rpow_add hZ_pos]; norm_num

        have h12 : 12 * C_omit + 1040 ≤ 2 * Z ^ (1 / 20 : ℝ) := by linarith only [hZ_1_20_C, hC_omit]
        -- Even cleaner: Z^(11/20) ≥ (2^20)^2 = 2^40 ≥ 2 * 1152 * 1600
        have h11_big : 2 * (1152 * 1600 : ℝ) ≤ Z ^ (11 / 20 : ℝ) := by
          have hsq : Z ^ (2 / 20 : ℝ) = (Z ^ (1 / 20 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_pos.le]; norm_num
          have h20_11 : Z ^ (2 / 20 : ℝ) ≤ Z ^ (11 / 20 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
          have h240 : 2 * (1152 * 1600 : ℝ) ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 2 := by norm_num
          have hpow : ((2 : ℝ) ^ (20 : ℕ)) ^ 2 ≤ (Z ^ (1 / 20 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hZ_1_20 2
          linarith only [h240, hpow, hsq, h20_11]
        rw [h1]
        nlinarith only [h12, h11_big, hC_omit, Real.rpow_pos_of_pos hZ_pos (1 / 20 : ℝ)]
      have hmul : Z ^ (9 / 10 : ℝ) = Z ^ (3 / 10 : ℝ) * Z ^ (6 / 10 : ℝ) := by
        rw [← Real.rpow_add hZ_pos]; norm_num
      have hstep : (12 * C_omit + 1040) * K_real * Z ^ (3 / 10 : ℝ) ≤
          Z ^ (9 / 10 : ℝ) * K_real / (1152 * 1600) := by
        rw [hmul, le_div_iff₀ (by norm_num)]
        have hpos_kz : 0 ≤ K_real * Z ^ (3 / 10 : ℝ) := by positivity
        have : (12 * C_omit + 1040) * K_real * Z ^ (3 / 10 : ℝ) * (1152 * 1600) =
            ((12 * C_omit + 1040) * (1152 * 1600)) * (K_real * Z ^ (3 / 10 : ℝ)) := by ring
        have h2 : Z ^ (3 / 10 : ℝ) * Z ^ (6 / 10 : ℝ) * K_real =
            Z ^ (6 / 10 : ℝ) * (K_real * Z ^ (3 / 10 : ℝ)) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_right hbig hpos_kz
      have h1040 : 1040 * K_real ≤ 1040 * K_real * Z ^ (3 / 10 : ℝ) := by
        nlinarith only [hK_pos, hZ_3_10_ge]
      linarith only [h4omit, h8D, h1040, hstep, hW_lb]
    have h4N : 4 * (W \ CostWindows.window P_sample.s i_start i_end).card + 8 * D ≤ W.card := by
      have hcast : ((4 * (W \ CostWindows.window P_sample.s i_start i_end).card + 8 * D : ℕ) : ℝ) ≤ (W.card : ℝ) := by
        push_cast; exact h4R
      exact_mod_cast hcast
    omega
  -- 2. Check `fit`: amount + 4 * K * D + surcharge ≤ margin θ * (3 * W.card / 4 * K)
  have hfit : CostWindows.amount P_sample P_sample.s (CostWindows.cover P_sample P_sample.s) K_real +
      4 * K_real * (D : ℝ) + CostWindows.surcharge P_sample (fun k => (P.loss ⊤ k : ℝ)) ≤
      CostWindows.margin θ * (3 * (W.card : ℝ) / 4 * K_real) := by
    have hZ_3_10_ge : 1 ≤ Z ^ (3 / 10 : ℝ) := Real.one_le_rpow hZ_ge1 (by norm_num)
    have hlhs : CostWindows.amount P_sample P_sample.s (CostWindows.cover P_sample P_sample.s) K_real +
        4 * K_real * (D : ℝ) + CostWindows.surcharge P_sample (fun k => (P.loss ⊤ k : ℝ)) ≤
        521 * Z ^ (3 / 10 : ℝ) * K_real ^ 2 := by
      have h4KD : 4 * K_real * (D : ℝ) ≤ 520 * K_real ^ 2 := by nlinarith only [hD_le, hK]
      have hQR : (Q + R) * K_real ^ 2 ≤ Z ^ (3 / 10 : ℝ) * K_real ^ 2 := by
        have hqr : Q + R ≤ Z ^ (3 / 10 : ℝ) := by linarith only [hle, hs0, hb0]
        nlinarith only [hqr, sq_nonneg K_real]
      have h520 : 520 * K_real ^ 2 ≤ 520 * Z ^ (3 / 10 : ℝ) * K_real ^ 2 := by
        nlinarith only [hZ_3_10_ge, sq_nonneg K_real]
      linarith only [hamount, hsurcharge, h4KD, hQR, h520]
    have hmargin_lb : Z ^ (-1 / 3 : ℝ) / (3616 : ℝ) ^ 4 ≤ CostWindows.margin θ := by
      unfold CostWindows.margin
      rw [div_pow]
      have hpow : (Z ^ (-1 / 12 : ℝ)) ^ 4 = Z ^ (-1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_pos.le]; norm_num
      rw [← hpow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hθ_lb 4) (by positivity)
    have hrhs : 521 * Z ^ (3 / 10 : ℝ) * K_real ^ 2 ≤
        CostWindows.margin θ * (3 * (W.card : ℝ) / 4 * K_real) := by
      have hmargin_nn : 0 ≤ CostWindows.margin θ := by unfold CostWindows.margin; positivity
      have h1 : (Z ^ (-1 / 3 : ℝ) / (3616 : ℝ) ^ 4) *
          (3 * (Z ^ (9 / 10 : ℝ) * K_real / (1152 * 1600)) / 4 * K_real) ≤
          CostWindows.margin θ * (3 * (W.card : ℝ) / 4 * K_real) := by
        gcongr
      refine le_trans ?_ h1
      have hcomb : Z ^ (-1 / 3 : ℝ) * Z ^ (9 / 10 : ℝ) = Z ^ (3 / 10 : ℝ) * Z ^ (8 / 30 : ℝ) := by
        rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]; norm_num
      have hZ_8_30 : (4 : ℝ) * (3616 : ℝ) ^ 4 * 1152 * 1600 * 521 ≤ 3 * Z ^ (8 / 30 : ℝ) := by
        have hpow5 : (Z ^ (1 / 20 : ℝ)) ^ 5 = Z ^ (5 / 20 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_pos.le]; norm_num
        have h5_8 : Z ^ (5 / 20 : ℝ) ≤ Z ^ (8 / 30 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
        have h2_100 : (4 : ℝ) * (3616 : ℝ) ^ 4 * 1152 * 1600 * 521 ≤ 3 * ((2 : ℝ) ^ (20 : ℕ)) ^ 5 := by
          norm_num
        have hp5 : ((2 : ℝ) ^ (20 : ℕ)) ^ 5 ≤ (Z ^ (1 / 20 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hZ_1_20 5
        linarith only [h2_100, hp5, hpow5, h5_8]
      have hrew : (Z ^ (-1 / 3 : ℝ) / (3616 : ℝ) ^ 4) *
          (3 * (Z ^ (9 / 10 : ℝ) * K_real / (1152 * 1600)) / 4 * K_real) =
          (3 * Z ^ (8 / 30 : ℝ) / ((4 : ℝ) * (3616 : ℝ) ^ 4 * 1152 * 1600)) *
            (Z ^ (3 / 10 : ℝ) * K_real ^ 2) := by
        have : Z ^ (-1 / 3 : ℝ) * Z ^ (9 / 10 : ℝ) = Z ^ (3 / 10 : ℝ) * Z ^ (8 / 30 : ℝ) := hcomb
        calc (Z ^ (-1 / 3 : ℝ) / (3616 : ℝ) ^ 4) *
              (3 * (Z ^ (9 / 10 : ℝ) * K_real / (1152 * 1600)) / 4 * K_real)
            = (3 * (Z ^ (-1 / 3 : ℝ) * Z ^ (9 / 10 : ℝ)) / ((4 : ℝ) * (3616 : ℝ) ^ 4 * 1152 * 1600)) *
                K_real ^ 2 := by ring
          _ = (3 * (Z ^ (3 / 10 : ℝ) * Z ^ (8 / 30 : ℝ)) / ((4 : ℝ) * (3616 : ℝ) ^ 4 * 1152 * 1600)) *
                K_real ^ 2 := by rw [this]
          _ = (3 * Z ^ (8 / 30 : ℝ) / ((4 : ℝ) * (3616 : ℝ) ^ 4 * 1152 * 1600)) *
                (Z ^ (3 / 10 : ℝ) * K_real ^ 2) := by ring
      rw [hrew, mul_assoc 521]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      linarith only [hZ_8_30]
    exact hlhs.trans hrhs
  -- 3. Apply CostWindows.qualified to contradict hdef!
  have hqual := CostWindows.qualified W (CostWindows.cover_support P_sample P_sample.s)
    hlower hupper hK hc_ge hθ_pos hθ_ub hW_sub hmany hfit
  unfold isDeficient at hdef
  linarith only [hqual, hdef]

/-- `SECOND-TERM.md` §3 eq. (6)–(10):
Given the full ordinary sample `P_all` on `P_set = P_all.s.image (fun i => (P_all.g i).z)`,
eq. (5) (`2 * |P_set| / K - (∑_{i ∈ P_all.s} (P_all.c i + 2)) / K^2 ≥ t + v + 5*s + R - J - C_5`),
and the self-payment bound `J + C_5 ≤ s + R / 2 + Q + 6 * b` for any minimizing subset `I ⊆ P_all.s`,
deduce the exact dichotomy required by `SecondTermFourier.second_term_fourier_bound`:
`t + v + 4 * s + R / 2 ≤ target P_set t ∨ target P_set t = 2 * t`. -/
theorem target_ge_or_clipped (P_all : Sample) (n : ℕ) (t K_real v s R J C_5 : ℝ)
    (hK_pos : 0 < K_real) (ht_pos : 0 < t) (hK_eq : K_real = (n : ℝ) / t)
    (hcard_le : P_all.s.card ≤ n) (hP_ne : P_all.s.Nonempty)
    (heq5 : t + v + 5 * s + R - J - C_5 ≤
      2 * (P_all.s.card : ℝ) / K_real - (∑ i ∈ P_all.s, (P_all.c i + 2)) / K_real ^ 2)
    (hself_pay : ∀ (S_idx : Finset ℕ) (hS : S_idx ⊆ P_all.s),
      let P_I := CostWindows.part P_all hS
      let b := ((P_all.s.card : ℝ) - (S_idx.card : ℝ)) / K_real
      let Q := CostWindows.amount P_I P_I.s (CostWindows.cover P_I P_I.s) K_real / K_real ^ 2
      J + C_5 ≤ s + R / 2 + Q + 6 * b) :
    let P_set := P_all.s.image (fun i => (P_all.g i).z)
    t + v + 4 * s + R / 2 ≤ ActivationBudget.target P_set t ∨
      ActivationBudget.target P_set t = 2 * t := by
  classical
  intro P_set
  have hmem := Finset.min'_mem (ActivationBudget.targetCosts P_set t)
    (by unfold ActivationBudget.targetCosts; exact insert_nonempty _ _)
  change ActivationBudget.target P_set t ∈ ActivationBudget.targetCosts P_set t at hmem
  unfold ActivationBudget.targetCosts at hmem
  rcases mem_insert.1 hmem with hclip | himg
  · exact Or.inr hclip
  · left
    obtain ⟨S, hS_pow, hS_eq⟩ := mem_image.1 himg
    have hS_sub : S ⊆ P_set := mem_powerset.1 hS_pow
    let S_idx := P_all.s.filter (fun i => (P_all.g i).z ∈ S)
    have hS_idx_sub : S_idx ⊆ P_all.s := filter_subset _ _
    have hS_img : S_idx.image (fun i => (P_all.g i).z) = S := by
      ext z
      simp only [S_idx, mem_image, mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hzi⟩, rfl⟩; exact hzi
      · intro hz
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (hS_sub hz)
        exact ⟨i, ⟨hi, hz⟩, rfl⟩
    have hcard_P : P_set.card = P_all.s.card :=
      card_image_of_injOn P_all.separate
    have hcard_S : S.card = S_idx.card := by
      rw [← hS_img]
      exact card_image_of_injOn (P_all.separate.mono hS_idx_sub)
    let P_I := CostWindows.part P_all hS_idx_sub
    let b : ℝ := ((P_all.s.card : ℝ) - (S_idx.card : ℝ)) / K_real
    let Q : ℝ := CostWindows.amount P_I P_I.s (CostWindows.cover P_I P_I.s) K_real / K_real ^ 2
    have hpay := hself_pay S_idx hS_idx_sub
    have hcov : CostWindows.cover P_I P_I.s = ActivationBudget.pointCover S := by
      rw [cover_eq_pointCover, ← hS_img]; rfl
    have hdisp : ActivationBudget.dispersion S =
        Q + 2 * (S_idx.card : ℝ) / K_real - (∑ i ∈ S_idx, (P_all.c i + 2)) / K_real ^ 2 := by
      dsimp only [Q]
      unfold CostWindows.amount CostWindows.term ActivationBudget.dispersion
      rw [hcov]
      have hPIs : P_I.s = S_idx := rfl
      have hPIc : P_I.c = P_all.c := rfl
      rw [hPIs, hPIc]
      have hsum : ∑ i ∈ S_idx, (P_all.c i + 2 - 2 * K_real) =
          (∑ i ∈ S_idx, (P_all.c i + 2)) - 2 * K_real * (S_idx.card : ℝ) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
      rw [hsum]
      field_simp [hK_pos.ne']
      ring
    have hsum_mono : ∑ i ∈ S_idx, (P_all.c i + 2) ≤ ∑ i ∈ P_all.s, (P_all.c i + 2) := by
      apply sum_le_sum_of_subset_of_nonneg hS_idx_sub
      intro i hi _
      have hci : 0 ≤ P_all.c i := CostWindows.charge_nonneg hi
      linarith only [hci]
    have hsum_div : (∑ i ∈ S_idx, (P_all.c i + 2)) / K_real ^ 2 ≤
        (∑ i ∈ P_all.s, (P_all.c i + 2)) / K_real ^ 2 :=
      div_le_div_of_nonneg_right hsum_mono (sq_nonneg K_real)
    have h2b : 2 * (S_idx.card : ℝ) / K_real = 2 * (P_all.s.card : ℝ) / K_real - 2 * b := by
      dsimp only [b]; ring
    have h8b : 8 * b ≤ 8 * t * (1 - (S.card : ℝ) / (P_set.card : ℝ)) := by
      rw [hcard_P, hcard_S]
      have hPpos : (0 : ℝ) < (P_all.s.card : ℝ) := Nat.cast_pos.2 (card_pos.2 hP_ne)
      have hPle : (P_all.s.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hcard_le
      have hdiff_nn : 0 ≤ (P_all.s.card : ℝ) - (S_idx.card : ℝ) := by
        have : S_idx.card ≤ P_all.s.card := Finset.card_le_card hS_idx_sub
        have : (S_idx.card : ℝ) ≤ (P_all.s.card : ℝ) := Nat.cast_le.2 this
        linarith only [this]
      have htK : t * K_real = (n : ℝ) := by rw [hK_eq]; field_simp [ht_pos.ne']
      have hrew1 : 8 * t * (1 - (S_idx.card : ℝ) / (P_all.s.card : ℝ)) =
          8 * ((t * K_real) / (P_all.s.card : ℝ)) * b := by
        dsimp only [b]; field_simp [hPpos.ne', hK_pos.ne']
      rw [hrew1, htK]
      have h1le : 1 ≤ (n : ℝ) / (P_all.s.card : ℝ) := (one_le_div hPpos).2 hPle
      have hb_nn : 0 ≤ b := div_nonneg hdiff_nn hK_pos.le
      nlinarith only [h1le, hb_nn]
    rw [← hS_eq, hdisp, h2b]
    linarith only [heq5, hsum_div, h8b, hpay]

end
end MultiplicationBudget.RollingFourier
