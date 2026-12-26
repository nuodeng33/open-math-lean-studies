module

public import RollingFourier.InterleavedRolling
public import RollingFourier.AsymptoticNumerics
public import RollingFourier.SecondTermFourier
public import RollingFourier.ChargeWiring
public import RollingFourier.SamplingCharge
public import RollingFourier.TerminalRetained
public import StableProfiles.Main

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags
open scoped NNReal
noncomputable section

private lemma two_pow_mono_real {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

/-- Global threshold constants for Chapter 5 end-to-end rolling Fourier bound. -/
def S₀_global : ℝ :=
  max ((2 : ℝ) ^ (410 : ℕ))
    (max ((32 * absCJ + 20000) ^ (20 : ℕ))
      ((2 : ℝ) ^ (⌈256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ)⌉₊)))

def N₀_global : ℝ :=
  max N₀_sched
    (max ((2 : ℝ) ^ (1000 : ℕ))
      ((256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ)) ^ (20 : ℕ)))

lemma S₀_global_ge_pow410 : (2 : ℝ) ^ (410 : ℕ) ≤ S₀_global := le_max_left _ _

lemma N₀_global_ge_sched : N₀_sched ≤ N₀_global := le_max_left _ _

lemma N₀_global_ge_pow1000 : (2 : ℝ) ^ (1000 : ℕ) ≤ N₀_global :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith only [h1, h2]

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (by linarith only [ih])

lemma PreparationTrace.ge_one {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (pt : PreparationTrace P d g p) : 1 ≤ g := by
  cases pt with
  | first _ => exact le_rfl
  | next _ _ _ => omega

/-- Helper: `SumTrace.taggedRows` has distinct levels in `Icc 1 d`. -/
lemma SumTrace.taggedRows_nodup_level {p q : Law} {d : ℕ} (s : SumTrace p d q) (h : ℕ) :
    ((s.taggedRows h).map Prod.fst).Nodup ∧
    ∀ j ∈ (s.taggedRows h).map Prod.fst, 1 ≤ j ∧ j ≤ d := by
  induction s generalizing h with
  | zero => simp [SumTrace.taggedRows]
  | @next d' _ prev step ih =>
    rcases ih (2 * h) with ⟨hnd, hrg⟩
    simp only [SumTrace.taggedRows, List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨⟨?_, hnd⟩, ?_⟩
    · intro hmem
      have := (hrg (d' + 1) hmem).2; omega
    · rintro j (rfl | hmem)
      · omega
      · have := hrg j hmem; omega

/-- Helper: `PreparationTrace.taggedRows` has distinct `(prep, level)` pairs. -/
lemma PreparationTrace.taggedRows_nodup_pair {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (pt : PreparationTrace P d g p) (h : ℕ) :
    ((pt.taggedRows h).map (fun tr => (tr.prep, tr.level))).Nodup ∧
    ∀ tr ∈ pt.taggedRows h, tr.prep ∈ Icc 1 g ∧ tr.level ∈ Icc 1 (prepLevels d tr.prep) := by
  induction pt with
  | first cur =>
    rcases cur.taggedRows_nodup_level h with ⟨hnd, hrg⟩
    simp only [PreparationTrace.taggedRows, List.map_map, Function.comp_def]
    refine ⟨?_, ?_⟩
    · have : (List.map (fun x : ℕ × PriceRow => (1, x.1)) (cur.taggedRows h)) =
          ((cur.taggedRows h).map Prod.fst).map (fun j => (1, j)) := by rw [List.map_map]; rfl
      rw [this]; exact hnd.map (fun a b hab => by simpa using hab)
    · intro tr htr
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 htr
      have hz1 := hrg z.1 (List.mem_map.2 ⟨z, hz, rfl⟩)
      refine ⟨by simp, mem_Icc.2 ⟨hz1.1, ?_⟩⟩
      unfold prepLevels; simp only [le_refl, ↓reduceIte]; exact hz1.2
  | @next i _ _ prev now merge ih =>
    have hi1 : 1 ≤ i := prev.ge_one
    rcases now.taggedRows_nodup_level h with ⟨hnd_now, hrg_now⟩
    rcases ih with ⟨hnd_prev, hrg_prev⟩
    simp only [PreparationTrace.taggedRows, List.map_cons, List.map_append, List.map_map,
      Function.comp_def, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨?_, ?_, hnd_prev, ?_⟩, ?_⟩
    · rintro (⟨z, hz, heq⟩ | ⟨tr, htr, heq⟩)
      · have hlv : z.1 = d (i + 1) + 1 := congrArg Prod.snd heq
        have := (hrg_now z.1 (List.mem_map.2 ⟨z, hz, rfl⟩)).2; omega
      · have hpr : tr.prep = i + 1 := congrArg Prod.fst heq
        have := (mem_Icc.1 (hrg_prev tr htr).1).2; omega
    · have : (List.map (fun x : ℕ × PriceRow => (i + 1, x.1)) (now.taggedRows h)) =
          ((now.taggedRows h).map Prod.fst).map (fun j => (i + 1, j)) := by rw [List.map_map]; rfl
      rw [this]; exact hnd_now.map (fun a b hab => by simpa using hab)
    · intro x hx y hy hxy
      obtain ⟨z, _, rfl⟩ := hx
      obtain ⟨tr, htr, rfl⟩ := hy
      have hpr : i + 1 = tr.prep := congrArg Prod.fst hxy
      have := (mem_Icc.1 (hrg_prev tr htr).1).2; omega
    · intro tr htr
      simp only [List.mem_cons, List.mem_append, List.mem_map] at htr
      rcases htr with rfl | ⟨z, hz, rfl⟩ | htr
      · dsimp only
        refine ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, mem_Icc.2 ⟨by omega, ?_⟩⟩
        unfold prepLevels; split_ifs <;> omega
      · dsimp only
        have hz1 := hrg_now z.1 (List.mem_map.2 ⟨z, hz, rfl⟩)
        refine ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, mem_Icc.2 ⟨hz1.1, ?_⟩⟩
        unfold prepLevels; split_ifs <;> omega
      · have hr := hrg_prev tr htr
        exact ⟨mem_Icc.2 ⟨(mem_Icc.1 hr.1).1, by have := (mem_Icc.1 hr.1).2; omega⟩, hr.2⟩

/-- Helper: injectivity of `idx ↦ ⟨tr.prep, tr.level⟩` on `pt.taggedRows h`. -/
lemma PreparationTrace.taggedRows_pair_inj {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (pt : PreparationTrace P d g p) (h : ℕ) :
    Function.Injective (fun idx : Fin (pt.taggedRows h).length =>
      (⟨(pt.taggedRows h)[idx.val].prep, (pt.taggedRows h)[idx.val].level⟩ : (_ : ℕ) × ℕ)) := by
  intro a b hab
  have hnd := (pt.taggedRows_nodup_pair h).1
  have hnd' := List.nodup_iff_injective_getElem.1 hnd
  have hlen : ((pt.taggedRows h).map (fun tr => (tr.prep, tr.level))).length = (pt.taggedRows h).length :=
    List.length_map _
  have hpair : ((pt.taggedRows h).map (fun tr => (tr.prep, tr.level)))[a.val]'(by omega) =
      ((pt.taggedRows h).map (fun tr => (tr.prep, tr.level)))[b.val]'(by omega) := by
    simp only [List.getElem_map]
    exact Prod.ext (congrArg Sigma.fst hab) (by simpa using congrArg Sigma.snd hab)
  have hval := hnd' (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hpair
  exact Fin.ext (by simpa using congrArg Fin.val hval)

lemma taggedRows_sum_R_le {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (pt : PreparationTrace P d g p) (h : ℕ) (R_all : ℕ → ℕ → ℝ)
    (hnn : ∀ i ∈ Icc 1 g, ∀ j ∈ Icc 1 (prepLevels d i), 0 ≤ R_all i j) :
    (∑ idx : Fin (pt.taggedRows h).length, R_all (pt.taggedRows h)[idx.val].prep (pt.taggedRows h)[idx.val].level) ≤
      ∑ i ∈ Icc 1 g, ∑ j ∈ Icc 1 (prepLevels d i), R_all i j := by
  have hrg := (pt.taggedRows_nodup_pair h).2
  let f : Fin (pt.taggedRows h).length → (_ : ℕ) × ℕ :=
    fun idx => ⟨(pt.taggedRows h)[idx.val].prep, (pt.taggedRows h)[idx.val].level⟩
  have hinj : Function.Injective f := pt.taggedRows_pair_inj h
  let S_dom : Finset ((_ : ℕ) × ℕ) := (Icc 1 g).sigma (fun i => Icc 1 (prepLevels d i))
  have hsub : Finset.univ.image f ⊆ S_dom := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := mem_image.1 hx
    exact mem_sigma.2 (hrg (pt.taggedRows h)[idx.val] (List.getElem_mem idx.isLt))
  calc (∑ idx : Fin (pt.taggedRows h).length, R_all (pt.taggedRows h)[idx.val].prep (pt.taggedRows h)[idx.val].level)
    _ = ∑ x ∈ Finset.univ.image f, R_all x.1 x.2 := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    _ ≤ ∑ x ∈ S_dom, R_all x.1 x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnn x.1 (mem_sigma.1 hx).1 x.2 (mem_sigma.1 hx).2)
    _ = ∑ i ∈ Icc 1 g, ∑ j ∈ Icc 1 (prepLevels d i), R_all i j := Finset.sum_sigma _ _ _

lemma PreparationTrace.tree_rows_length_le {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (pt : PreparationTrace P d g p) (h : ℕ) :
    (pt.tree.rows h).length ≤ ∑ i ∈ Icc 1 g, prepLevels d i := by
  have hlen : (pt.tree.rows h).length = (pt.taggedRows h).length := by
    rw [← pt.tagged_rows h, List.length_map]
  rw [hlen]
  have hrg := (pt.taggedRows_nodup_pair h).2
  let f : Fin (pt.taggedRows h).length → (_ : ℕ) × ℕ :=
    fun idx => ⟨(pt.taggedRows h)[idx.val].prep, (pt.taggedRows h)[idx.val].level⟩
  have hinj : Function.Injective f := pt.taggedRows_pair_inj h
  let S_dom : Finset ((_ : ℕ) × ℕ) := (Icc 1 g).sigma (fun i => Icc 1 (prepLevels d i))
  have hsub : Finset.univ.image f ⊆ S_dom := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := mem_image.1 hx
    exact mem_sigma.2 (hrg (pt.taggedRows h)[idx.val] (List.getElem_mem idx.isLt))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, Finset.card_sigma] at hc
  simpa [Nat.card_Icc] using hc

/-- Helper: `sched.L sched.g ≤ 5 * s_real` from `hrem_ub` and window `0` of prep `g`. -/
lemma sched_Lg_le_five_s {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) :
    sched.L sched.g ≤ 5 * s_real := by
  set K_real := (n : ℝ) / logTwo (n : ℝ)
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hpg : sched.g ∈ Icc 1 sched.g := mem_Icc.2 ⟨sched.hg_ge, le_rfl⟩
  have hLg_100 := sched_L_ge_pow100 sched hs_pos sched.g hpg
  have ⟨hdg_pos, _, _, _⟩ := canonD_specs (sched.L sched.g) hLg_100
  rw [← sched.hd_eq sched.g hpg] at hdg_pos
  have hw0 := sched.hw_range sched.g hpg 0 (by unfold prepLevels; split_ifs <;> omega)
  have hsub : availGates P K_real (sched.w_start sched.g 0) (sched.w_end sched.g 0) ⊆
      availGates P K_real (sched.b_start (sched.g + 1)) (sched.b_end (sched.g + 1)) := by
    intro x hx
    unfold availGates at hx ⊢; rw [mem_filter, mem_Ico] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, hx.2⟩
  have hc := Finset.card_le_card hsub
  rw [sched.hw_card sched.g hpg 0 (by unfold prepLevels; split_ifs <;> omega), sched.hb_rem_card] at hc
  have hfl : sched.L sched.g * K_real / 64 - 1 ≤ (targetWinSize K_real sched.L sched.g 1 : ℝ) := by
    unfold targetWinSize; simp only [Nat.cast_one, one_pow, mul_one]
    linarith [Nat.lt_floor_add_one (sched.L sched.g * K_real / 64)]
  have hcr : (targetWinSize K_real sched.L sched.g 1 : ℝ) ≤ (sched.rem_size : ℝ) := by exact_mod_cast hc
  have hrem : (sched.rem_size : ℝ) ≤ s_real * K_real / 16 := sched.hrem_ub
  have hs_K : (64 : ℝ) ≤ s_real * K_real := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ sched.L sched.g * K_real := by nlinarith only [hLg_100, hK_ge1]
    have h64 : (64 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) / 64 - 1 := by norm_num
    linarith only [hfl, hcr, hrem, h1, h64]
  have hmul : sched.L sched.g * K_real ≤ 5 * s_real * K_real := by linarith only [hfl, hcr, hrem, hs_K]
  nlinarith only [hmul, hK_pos]

/-- Helper: non-deficient preparation sampling charge bound matching `total_sampling_charge_bound_abs`. -/
lemma good_prep_sampling_charge_le {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) (hp : p ∈ Icc 1 sched.g) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    (∑ j ∈ Icc 1 (prepLevels sched.d p),
      thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j *
        ((poolSize K_real (sched.L p) j : ℝ) / K_real)) ≤
      644 * (sched.L p) ^ (-1 / 30 : ℝ) +
        16 * ((Real.log (sched.L p) / Real.log 2) ^ 5 + 1) *
          (2 : ℝ) ^ (-((Real.log (sched.L p) / Real.log 2) ^ (2 / 5 : ℝ) / 64)) := by
  intro K_real
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hLp_100 := sched_L_ge_pow100 sched hs_pos p hp
  have hLp_ge2 : (2 : ℝ) ≤ sched.L p := le_trans (by norm_num) hLp_100
  have hLp_pos : 0 < sched.L p := by linarith only [hLp_ge2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u := Real.log (sched.L p) / Real.log 2
  have hu_ge100 : (100 : ℝ) ≤ u := by
    have h1 := Real.log_le_log (by positivity) hLp_100
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have ⟨hdp_pos, hdp_lb, _, hdp_ub⟩ := canonD_specs (sched.L p) hLp_100
  rw [← sched.hd_eq p hp] at hdp_pos hdp_lb hdp_ub
  have hterm : ∀ j ∈ Icc 1 (prepLevels sched.d p),
      thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j *
        ((poolSize K_real (sched.L p) j : ℝ) / K_real) ≤
        2 * (sched.L p) ^ (-5 / 96 : ℝ) +
          4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    have hj_ub : j ≤ prepLevels sched.d p := (mem_Icc.1 hj).2
    by_cases hjeq1 : j = 1
    · subst hjeq1
      have hcw : canonWold K_real sched.L sched.d p 1 = sched.L p * K_real / 2 := by
        unfold canonWold; simp
      rw [hcw]
      have h1 := nondeficient_level_charge_one K_real (sched.L p) hK_ge1 hLp_ge2
      dsimp only at h1
      have hpow_le : (sched.L p) ^ (-31 / 32 : ℝ) ≤ (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
        have hLp_eq : sched.L p = (2 : ℝ) ^ u := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : Real.log 2 * u = Real.log (sched.L p) := mul_div_cancel₀ _ hlog2.ne'
          rw [this, Real.exp_log hLp_pos]
        rw [hLp_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hu25 : u ^ (2 / 5 : ℝ) ≤ u := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hu_ge100]) (by norm_num : (2 / 5 : ℝ) ≤ 1)
        linarith only [hu25, hu_pos]
      have h4 : 4 * u ^ 4 * (sched.L p) ^ (-31 / 32 : ℝ) ≤ 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by gcongr
      unfold thetaLevel; simp only [Nat.cast_one]
      linarith only [h1, h4]
    · by_cases hj_le_d : j ≤ sched.d p
      · have hcw : canonWold K_real sched.L sched.d p j = (poolSize K_real (sched.L p) (j - 1) : ℝ) := by
          unfold canonWold; simp only [show ¬ j ≤ 1 by omega, ↓reduceIte, hj_le_d]
        rw [hcw]
        have hWold_ge : (poolSize K_real (sched.L p) (j - 1) : ℝ) / 2 ≤
            (poolSize K_real (sched.L p) (j - 1) : ℝ) := by linarith [poolSize_ge K_real (sched.L p) (j - 1)]
        have h2 := nondeficient_level_charge_ge_two K_real (sched.L p)
          (poolSize K_real (sched.L p) (j - 1) : ℝ) j hK_ge1 hLp_ge2 (by omega) hWold_ge
        simpa [thetaLevel, u] using h2
      · have hj_eq : j = sched.d p + 1 := by unfold prepLevels at hj_ub; split_ifs at hj_ub <;> omega
        have hp2 : 2 ≤ p := by unfold prepLevels at hj_ub; split_ifs at hj_ub <;> omega
        have hK_le_W : K_real ≤ canonWold K_real sched.L sched.d p j := by
          unfold canonWold
          simp only [show ¬ j ≤ 1 by omega, show ¬ j ≤ sched.d p by omega, show ¬ p ≤ 1 by omega, ↓reduceIte]
          apply le_min
          · have h1 := poolSize_ge K_real (sched.L p) (sched.d p)
            have h2 : (1 : ℝ) ≤ (sched.L p) ^ (1 / (32 * Real.sqrt (sched.d p : ℝ))) :=
              Real.one_le_rpow (by linarith only [hLp_ge2]) (by positivity)
            nlinarith only [h1, h2, hK_pos]
          · have hp1 : p - 1 ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hp).2; omega⟩
            have hLprev : (1 : ℝ) ≤ sched.L (p - 1) :=
              le_trans (by norm_num) (sched_L_ge_pow100 sched hs_pos (p - 1) hp1)
            have h1 := poolSize_ge K_real (sched.L (p - 1)) (if p = 2 then sched.d 1 else sched.d (p - 1) + 1)
            have h2 : (1 : ℝ) ≤ (sched.L (p - 1)) ^ (1 / (32 * Real.sqrt ((if p = 2 then sched.d 1 else sched.d (p - 1) + 1 : ℕ) : ℝ))) :=
              Real.one_le_rpow hLprev (by positivity)
            nlinarith only [h1, h2, hK_pos]
        have hKW_le1 : K_real / canonWold K_real sched.L sched.d p j ≤ 1 :=
          (div_le_one (lt_of_lt_of_le hK_pos hK_le_W)).2 hK_le_W
        have h2d_ge : sched.L p ≤ (2 : ℝ) ^ (sched.d p) := by
          have h1 : (2 : ℝ) ^ (16 : ℕ) * sched.L p ≤ ((2 ^ 16 * 2 ^ sched.d p : ℕ) : ℝ) := by
            have h2 : (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (71 : ℕ) * logTwo (sched.L p) := by
              have : (1 : ℝ) ≤ logTwo (sched.L p) := by unfold logTwo; linarith only [hu_ge100]
              nlinarith [show (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (71 : ℕ) by norm_num]
            nlinarith only [hdp_lb, h2, hLp_pos]
          push_cast at h1; linarith only [h1]
        have h2neg : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ (sched.L p) ^ (-1 / 2 : ℝ) := by
          have h1 : (sched.L p) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by
            calc (sched.L p) ^ (1 / 2 : ℝ)
              _ ≤ ((2 : ℝ) ^ (sched.d p)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hLp_pos.le h2d_ge (by norm_num)
              _ = (2 : ℝ) ^ ((sched.d p : ℝ) / 2) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
              _ ≤ (2 : ℝ) ^ ((j : ℝ) / 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hj_eq]; push_cast; linarith)
          rw [show (-(j : ℝ) / 2) = -((j : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
              show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hLp_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hLp_pos _) h1
        have hbase : (poolSize K_real (sched.L p) j : ℝ) / K_real ≤ 2 * (sched.L p) ^ (1 / 32 : ℝ) :=
          (div_le_iff₀ hK_pos).2 (by linarith [poolSize_le_base K_real (sched.L p) j hK_ge1 (by linarith only [hLp_ge2]) hj1])
        have hθ_le : thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j ≤
            (sched.L p) ^ (-1 / 12 : ℝ) + u ^ 4 * (sched.L p) ^ (-1 / 2 : ℝ) := by
          unfold thetaLevel
          apply max_le
          · linarith [show 0 ≤ u ^ 4 * (sched.L p) ^ (-1 / 2 : ℝ) by positivity]
          · have hKW_nn : 0 ≤ K_real / canonWold K_real sched.L sched.d p j := div_nonneg hK_pos.le (lt_of_lt_of_le hK_pos hK_le_W).le
            have hmul1 : u ^ 4 * (2 : ℝ) ^ (-(j : ℝ) / 2) * (K_real / canonWold K_real sched.L sched.d p j) ≤
                u ^ 4 * (sched.L p) ^ (-1 / 2 : ℝ) * 1 := by gcongr
            linarith [hmul1, Real.rpow_nonneg hLp_pos.le (-1 / 12 : ℝ)]
        have h1 : (sched.L p) ^ (-1 / 12 : ℝ) * (2 * (sched.L p) ^ (1 / 32 : ℝ)) = 2 * (sched.L p) ^ (-5 / 96 : ℝ) := by
          calc _ = 2 * ((sched.L p) ^ (-1 / 12 : ℝ) * (sched.L p) ^ (1 / 32 : ℝ)) := by ring
            _ = 2 * (sched.L p) ^ (-1 / 12 + 1 / 32 : ℝ) := by rw [← Real.rpow_add hLp_pos]
            _ = _ := by norm_num
        have h2 : u ^ 4 * (sched.L p) ^ (-1 / 2 : ℝ) * (2 * (sched.L p) ^ (1 / 32 : ℝ)) ≤
            4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
          have heq : (sched.L p) ^ (-1 / 2 : ℝ) * (sched.L p) ^ (1 / 32 : ℝ) = (sched.L p) ^ (-15 / 32 : ℝ) := by
            rw [← Real.rpow_add hLp_pos]; norm_num
          have hpow_le : (sched.L p) ^ (-15 / 32 : ℝ) ≤ (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
            have hLp_eq : sched.L p = (2 : ℝ) ^ u := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              have : Real.log 2 * u = Real.log (sched.L p) := mul_div_cancel₀ _ hlog2.ne'
              rw [this, Real.exp_log hLp_pos]
            rw [hLp_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hu25 : u ^ (2 / 5 : ℝ) ≤ u := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hu_ge100]) (by norm_num : (2 / 5 : ℝ) ≤ 1)
            linarith only [hu25, hu_pos]
          calc u ^ 4 * (sched.L p) ^ (-1 / 2 : ℝ) * (2 * (sched.L p) ^ (1 / 32 : ℝ))
            _ = 2 * u ^ 4 * ((sched.L p) ^ (-1 / 2 : ℝ) * (sched.L p) ^ (1 / 32 : ℝ)) := by ring
            _ = 2 * u ^ 4 * (sched.L p) ^ (-15 / 32 : ℝ) := by rw [heq]
            _ ≤ 2 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by gcongr
            _ ≤ 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
                have : 0 ≤ u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by positivity
                linarith
        calc thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j *
              ((poolSize K_real (sched.L p) j : ℝ) / K_real)
          _ ≤ ((sched.L p) ^ (-1 / 12 : ℝ) + u ^ 4 * (sched.L p) ^ (-1 / 2 : ℝ)) * (2 * (sched.L p) ^ (1 / 32 : ℝ)) := by
              gcongr
          _ = (sched.L p) ^ (-1 / 12 : ℝ) * (2 * (sched.L p) ^ (1 / 32 : ℝ)) +
              u ^ 4 * (sched.L p) ^ (-1 / 2 : ℝ) * (2 * (sched.L p) ^ (1 / 32 : ℝ)) := by ring
          _ ≤ 2 * (sched.L p) ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
              linarith only [h1, h2]
  have hsum : (∑ j ∈ Icc 1 (prepLevels sched.d p),
      thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j *
        ((poolSize K_real (sched.L p) j : ℝ) / K_real)) ≤
      (prepLevels sched.d p : ℝ) * (2 * (sched.L p) ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64))) := by
    calc _ ≤ ∑ _j ∈ Icc 1 (prepLevels sched.d p),
          (2 * (sched.L p) ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64))) :=
        Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hdp_ub_u : (sched.d p : ℝ) ≤ 3 * u := hdp_ub
  have hprep_ub : (prepLevels sched.d p : ℝ) ≤ 4 * u := by
    unfold prepLevels; split_ifs
    · linarith only [hdp_ub_u, hu_ge100]
    · push_cast; linarith only [hdp_ub_u, hu_ge100]
  have hu_rpow : u ≤ 107 * (sched.L p) ^ (3 / 160 : ℝ) :=
    log_div_log2_le_rpow (sched.L p) (by linarith only [hLp_ge2])
  have htermA : (prepLevels sched.d p : ℝ) * (2 * (sched.L p) ^ (-5 / 96 : ℝ)) ≤
      644 * (sched.L p) ^ (-1 / 30 : ℝ) := by
    have h1 : (prepLevels sched.d p : ℝ) ≤ 322 * (sched.L p) ^ (3 / 160 : ℝ) := by
      have h2 : (prepLevels sched.d p : ℝ) ≤ (sched.d p : ℝ) + 1 := by
        unfold prepLevels; split_ifs
        · linarith
        · push_cast; linarith
      have h3 : (1 : ℝ) ≤ (sched.L p) ^ (3 / 160 : ℝ) := Real.one_le_rpow (by linarith only [hLp_ge2]) (by norm_num)
      linarith only [h2, hdp_ub_u, hu_rpow, h3]
    have hmul : (sched.L p) ^ (3 / 160 : ℝ) * (sched.L p) ^ (-5 / 96 : ℝ) = (sched.L p) ^ (-1 / 30 : ℝ) := by
      rw [← Real.rpow_add hLp_pos]; norm_num
    calc (prepLevels sched.d p : ℝ) * (2 * (sched.L p) ^ (-5 / 96 : ℝ))
      _ ≤ (322 * (sched.L p) ^ (3 / 160 : ℝ)) * (2 * (sched.L p) ^ (-5 / 96 : ℝ)) := by gcongr
      _ = 644 * ((sched.L p) ^ (3 / 160 : ℝ) * (sched.L p) ^ (-5 / 96 : ℝ)) := by ring
      _ = 644 * (sched.L p) ^ (-1 / 30 : ℝ) := by rw [hmul]
  have htermB : (prepLevels sched.d p : ℝ) * (4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64))) ≤
      16 * (u ^ 5 + 1) * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
    calc (prepLevels sched.d p : ℝ) * (4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)))
      _ ≤ (4 * u) * (4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64))) := by gcongr
      _ = 16 * u ^ 5 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by ring
      _ ≤ 16 * (u ^ 5 + 1) * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
          have : 0 ≤ (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by positivity
          linarith
  calc (∑ j ∈ Icc 1 (prepLevels sched.d p),
        thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j *
          ((poolSize K_real (sched.L p) j : ℝ) / K_real))
    _ ≤ (prepLevels sched.d p : ℝ) * (2 * (sched.L p) ^ (-5 / 96 : ℝ)) +
        (prepLevels sched.d p : ℝ) * (4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64))) := by linarith only [hsum]
    _ ≤ 644 * (sched.L p) ^ (-1 / 30 : ℝ) + 16 * (u ^ 5 + 1) * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
        linarith only [htermA, htermB]

/-- Helper: deficient preparation sampling charge bound matching `total_sampling_charge_bound_abs`. -/
lemma def_prep_sampling_charge_le {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) (hp : p ∈ Icc 1 sched.g) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    2 * (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) / K_real ≤
      1288 * (sched.L p) ^ (1 / 20 : ℝ) := by
  intro K_real
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hLp_100 := sched_L_ge_pow100 sched hs_pos p hp
  have ⟨_, _, _, hdp_ub⟩ := canonD_specs (sched.L p) hLp_100
  rw [← sched.hd_eq p hp] at hdp_ub
  have hsub : Icc 1 (prepLevels sched.d p) ⊆ Icc 1 (sched.d p + 1) := by
    intro j hj; rw [mem_Icc] at hj ⊢
    unfold prepLevels at hj; split_ifs at hj <;> omega
  have h1 : (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) ≤
      ∑ j ∈ Icc 1 (sched.d p + 1), (poolSize K_real (sched.L p) j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  have h2 := prep_sampling_gates_total K_real (sched.L p) (sched.d p) hK_ge1 (le_trans (by norm_num) hLp_100) hdp_ub
  have h3 : 2 * (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) ≤
      1288 * (sched.L p) ^ (1 / 20 : ℝ) * K_real := by linarith only [h1, h2]
  exact (div_le_iff₀ hK_pos).2 h3

/-- Helper: construct `P_all : StableProfiles.Sample` and barriers on `s_all = (Icc 1 g).biUnion idx`. -/
lemma build_global_sample_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound p_cut : ℕ} {s_real : ℝ}
    (valid : P.Valid bound n) (hp_cut : p_cut ≤ n)
    (sched : BlockSchedule P n p_cut s_real)
    (s₀ : Reach P 0) (act : ℕ → Option (ℕ × ℕ)) (G idx : ℕ → Finset ℕ) (H_hold : Finset ℕ)
    (hunion_ord : (Icc 1 sched.g).biUnion idx ∪ H_hold =
      ((Icc 1 sched.g).biUnion (fun p => availGates P ((n : ℝ) / logTwo (n : ℝ)) (sched.b_start p) (sched.b_end p))).filter
        (fun u => act u = none))
    (hG_eq : ∀ p ∈ Icc 1 sched.g, G p = (idx p).image (replayPivot valid s₀ act)) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    let end_pos := sched.b_end (sched.g + 1)
    let s_all := (Icc 1 sched.g).biUnion idx
    ∃ P_all : StableProfiles.Sample,
      P_all.s = s_all ∧
      P_all.s.image (fun i => (P_all.g i).z) = sourceUnionOne sched.g G ∧
      (∀ i ∈ P_all.s, i ∈ availGates P K_real sched.D p_cut ∧ i < end_pos ∧ act i = none) ∧
      (∀ i ∈ P_all.s, P_all.c i ≤ (P.loss ⊤ i : ℝ)) ∧
      (∀ i ∈ P_all.s, (P.loss ⊤ i : ℝ) - P_all.c i = routeOrdinaryLoss valid s₀ act i) ∧
      (∀ (S_idx : Finset ℕ) (hS : S_idx ⊆ P_all.s) (i : ℕ),
        sched.D ≤ i → i ≤ p_cut → ∃ m, CostWindows.Barrier (CostWindows.part P_all hS) i m sched.D) := by
  classical
  intro K_real end_pos s_all
  have hD_pos : 0 < sched.D := by rw [sched.hD_eq]; omega
  have hend_le_pcut : end_pos ≤ p_cut := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.2
  have hs_all_ord : ∀ u ∈ s_all, u ∈ availGates P K_real sched.D p_cut ∧ u < end_pos ∧ act u = none := by
    intro u hu
    have hu_ord : u ∈ ((Icc 1 sched.g).biUnion (fun p => availGates P K_real (sched.b_start p) (sched.b_end p))).filter
        (fun x => act x = none) := by
      rw [← hunion_ord]; exact mem_union_left _ hu
    rw [mem_filter] at hu_ord
    obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hu_ord.1
    have hrg := sched.hb_range p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩)
    have hbe_le : sched.b_end p ≤ end_pos := by
      have h1 := sched_b_end_le_b_start sched (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) le_rfl
      have h2 := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.1
      omega
    unfold availGates at hpu ⊢; rw [mem_filter, mem_Ico] at hpu ⊢
    exact ⟨⟨⟨by omega, by omega⟩, hpu.2⟩, by omega, hu_ord.2⟩
  have hs_all_lt : ∀ i ∈ s_all,
      ∃ (hi : 0 + i < n),
        (choose_gate_plan valid hi (replayPrefix valid s₀ act i (by omega)).property).a <
        (choose_gate_plan valid hi (replayPrefix valid s₀ act i (by omega)).property).z := by
    intro i hi
    have hi' := hs_all_ord i hi
    have hlt : 0 + i < n := by omega
    have hloss : P.loss ⊤ (0 + i) < sched.D := by
      have hav := hi'.1; unfold availGates at hav; rw [mem_filter, mem_Ico] at hav
      have hcl : (P.loss ⊤ i : ℝ) ≤ (⌈128 * K_real⌉₊ : ℝ) := hav.2.trans (Nat.le_ceil _)
      have hnat : P.loss ⊤ i ≤ ⌈128 * K_real⌉₊ := by exact_mod_cast hcl
      rw [sched.hD_eq]; dsimp only [K_real] at hnat; simp only [Nat.zero_add]; omega
    have hav := hi'.1; unfold availGates at hav; rw [mem_filter, mem_Ico] at hav
    have hpos := ord_gate_pos_of_avail (D := sched.D) valid (replayPrefix valid s₀ act i (by omega)) hlt (by omega) hloss
    exact ⟨hlt, hpos.2.1⟩
  let g_row : ℕ → StableProfiles.Row := fun i =>
    if hi : i ∈ s_all then
      let hlt : 0 + i < n := (hs_all_lt i hi).choose
      let gp := choose_gate_plan valid hlt (replayPrefix valid s₀ act i (by omega)).property
      ⟨gp.a, gp.z, (hs_all_lt i hi).choose_spec⟩
    else ⟨0, 1, Nat.zero_lt_one⟩
  let D_row : ℕ → Finset ℕ := fun i =>
    if hi : i ≤ n then (replayPrefix valid s₀ act i (by omega)).val else ∅
  let c_row : ℕ → ℝ := fun i =>
    if hi : 0 + i < n then
      let q := replayPrefix valid s₀ act i (by omega)
      let gp := choose_gate_plan valid hi q.property
      (charge q.val gp.a gp.b gp.z : ℝ)
    else 0
  have hkeep : ∀ i ∈ s_all, ∀ j ∈ s_all, j < i → (g_row j).z ∈ D_row i := by
    intro i hi j hj hji
    have hi' := hs_all_ord i hi; have hj' := hs_all_ord j hj
    have hlt_j : 0 + j < n := by omega
    have hle_i : i ≤ n := by omega
    dsimp only [g_row, D_row]
    simp only [hj, hle_i, ↓reduceDIte]
    have hlt_j' : j < n := by omega
    have hpiv := replayPivot_mem_after valid s₀ act hji hle_i hj'.2.2
    simpa [replayPivot, hlt_j'] using hpiv
  have hchosen : ∀ i ∈ s_all, ∃ b, Selection P i (D_row i) (g_row i).a b (g_row i).z ∧
      (charge (D_row i) (g_row i).a b (g_row i).z : ℝ) ≤ c_row i := by
    intro i hi
    have hi' := hs_all_ord i hi
    have hlt_i : 0 + i < n := by omega
    have hle_i : i ≤ n := by omega
    dsimp only [g_row, D_row, c_row]
    simp only [hi, hlt_i, hle_i, ↓reduceDIte]
    let q := replayPrefix valid s₀ act i (by omega)
    let gp := choose_gate_plan valid hlt_i q.property
    refine ⟨gp.b, ?_, le_rfl⟩
    simpa only [Nat.zero_add] using gp.select
  obtain ⟨P_all, hPall_s, hPall_g, hPall_old, hPall_c⟩ :=
    StableProfiles.of_ordinary s_all g_row D_row c_row hkeep hchosen
  have hPall_c_le : ∀ i ∈ P_all.s, P_all.c i ≤ (P.loss ⊤ i : ℝ) := by
    intro i hi
    rw [hPall_s] at hi; rw [hPall_c]
    have hi' := hs_all_ord i hi
    have hlt : 0 + i < n := by omega
    dsimp only [c_row]; simp only [hlt, ↓reduceDIte]
    have hle := (choose_gate_plan valid hlt (replayPrefix valid s₀ act i (by omega)).property).select.le
    simpa only [Nat.zero_add] using (Nat.cast_le (α := ℝ)).2 hle
  refine ⟨P_all, hPall_s, ?_, fun i hi => hs_all_ord i (hPall_s ▸ hi), hPall_c_le, ?_, ?_⟩
  · rw [hPall_s, hPall_g]
    unfold sourceUnionOne indices
    ext z; dsimp only [s_all]; simp only [mem_image, mem_biUnion]
    constructor
    · rintro ⟨u, ⟨p, hp, hup⟩, rfl⟩
      have hu_all : u ∈ s_all := mem_biUnion.2 ⟨p, hp, hup⟩
      have hu := hs_all_ord u hu_all
      have hlt' : u < n := by omega
      refine ⟨p, hp, ?_⟩
      rw [hG_eq p hp]
      exact mem_image.2 ⟨u, hup, by simp [g_row, replayPivot, hu_all, hlt']⟩
    · rintro ⟨p, hp, hz⟩
      rw [hG_eq p hp] at hz
      obtain ⟨u, hup, rfl⟩ := mem_image.1 hz
      have hu_all : u ∈ s_all := mem_biUnion.2 ⟨p, hp, hup⟩
      have hu := hs_all_ord u hu_all
      have hlt' : u < n := by omega
      exact ⟨u, ⟨p, hp, hup⟩, by simp [g_row, replayPivot, hu_all, hlt']⟩
  · intro i hi
    rw [hPall_s] at hi; rw [hPall_c]
    have hi' := hs_all_ord i hi
    have hlt : 0 + i < n := by omega
    dsimp only [c_row, routeOrdinaryLoss]; simp only [hlt, ↓reduceDIte]
    have hle := (choose_gate_plan valid hlt (replayPrefix valid s₀ act i (by omega)).property).select.le
    rw [Nat.cast_sub hle]; simp only [Nat.zero_add]
  · intro S_idx hS i hDi hip
    let s_i := replayPrefix valid s₀ act i (by omega)
    have hpos_i : sched.D ≤ (s_i.val.filter fun a => 0 < a).card := by
      have hcard_i : s_i.val.card = i + 2 := by
        simpa only [Nat.zero_add] using s_i.property.reached.card valid (by omega : 0 + i ≤ n)
      have hsp := Finset.card_filter_add_card_filter_not (s := s_i.val) (fun a => 0 < a)
      have hz : (s_i.val.filter fun a => ¬ 0 < a).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb => by rw [mem_filter] at ha hb; omega
      omega
    obtain ⟨m, hm_pos, hm_few, hm_many⟩ := exists_dth_largest_pos s_i.val sched.D hD_pos hpos_i
    refine ⟨m, CostWindows.barrier_of_rank (CostWindows.part P_all hS) i m sched.D s_i.val
      hm_pos hm_few hm_many ?_ ?_⟩
    · intro j hj hji
      have hj_all : j ∈ s_all := hPall_s ▸ hS hj
      have hj' := hs_all_ord j hj_all
      have hlt_j : 0 + j < n := by omega
      change (P_all.g j).z ∈ s_i.val
      rw [hPall_g]; dsimp only [g_row]; simp only [hj_all, ↓reduceDIte]
      have hlt_j' : j < n := by omega
      have hpiv := replayPivot_mem_after valid s₀ act hji (by omega) hj'.2.2
      simpa [replayPivot, hlt_j'] using hpiv
    · intro j hj hij
      have hj_all : j ∈ s_all := hPall_s ▸ hS hj
      have hj' := hs_all_ord j hj_all
      change s_i.val ⊆ P_all.old j ∧ P_all.c j < (sched.D : ℝ)
      refine ⟨?_, ?_⟩
      · rw [hPall_old]; dsimp only [D_row]; simp only [show j ≤ n by omega, ↓reduceDIte]
        exact replayPrefix_persists valid s₀ act i j hij (by omega)
      · have hc_le := hPall_c_le j (hS hj)
        have hloss_lt : (P.loss ⊤ j : ℝ) < (sched.D : ℝ) := by
          have hav := hj'.1; unfold availGates at hav; rw [mem_filter] at hav
          have h1 : (P.loss ⊤ j : ℝ) ≤ (⌈128 * K_real⌉₊ : ℝ) := hav.2.trans (Nat.le_ceil _)
          rw [sched.hD_eq]; push_cast; dsimp only [K_real] at h1; linarith only [h1]
        linarith only [hc_le, hloss_lt]

/-- Helper: `t = logTwo n` basic asymptotic bounds for `n ≥ N₀_global` and `s ≥ S₀_global`. -/
lemma global_log_bounds {n : ℕ} {s_real : ℝ}
    (hn : N₀_global ≤ (n : ℝ)) (hs_lo : S₀_global ≤ s_real) (hs_hi : s_real ≤ logTwo (n : ℝ) / 8) :
    let t := logTwo (n : ℝ)
    let v := logTwo t
    let K_real := (n : ℝ) / t
    (1000 : ℝ) ≤ t ∧ 0 ≤ v ∧ v ≤ t / 4 ∧ 1 ≤ K_real ∧ 2 * t ≤ K_real ∧ t ≤ (n : ℝ) ∧
    (2560 : ℝ) ≤ t ∧ t ^ 2 ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
  intro t v K_real
  have hn_1000 : (2 : ℝ) ^ (1000 : ℕ) ≤ (n : ℝ) := N₀_global_ge_pow1000.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_1000
  have hs_410 : (2 : ℝ) ^ (410 : ℕ) ≤ s_real := S₀_global_ge_pow410.trans hs_lo
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_ge1000 : (1000 : ℝ) ≤ t := by
    have h1 := Real.log_le_log (by positivity) hn_1000; rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  have ht_pos : 0 < t := by linarith only [ht_ge1000]
  have hv_nn : 0 ≤ v := div_nonneg (Real.log_nonneg (by linarith only [ht_ge1000])) hlog2.le
  have hv_le_t4 : v ≤ t / 4 := by
    have h1 := logTwo_le_rpow t (1 / 2) ht_pos (by norm_num)
    have ⟨hl1, _⟩ := log2_bounds
    have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by linarith only [hl1]
    have h3 : v ≤ 4 * t ^ (1 / 2 : ℝ) := h1.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith only [h2, Real.rpow_pos_of_pos ht_pos (1 / 2 : ℝ)]))
    have h4 : (16 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
      have ha := Real.rpow_le_rpow (by positivity) (show (256 : ℝ) ≤ t by linarith only [ht_ge1000]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)] at ha
      simpa using ha
    have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add ht_pos]; norm_num
    nlinarith only [h3, h4, hsq, Real.rpow_pos_of_pos ht_pos (1 / 2 : ℝ)]
  have ht2_n20 : t ^ 2 ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have ha := logTwo_le_rpow (n : ℝ) (1 / 80) hn_pos (by norm_num)
    have ⟨hl1, _⟩ := log2_bounds
    have hb : (1 / 160 : ℝ) ≤ (1 / 80 : ℝ) * Real.log 2 := by linarith only [hl1]
    have hc : t ≤ 160 * (n : ℝ) ^ (1 / 80 : ℝ) :=
      ha.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith only [hb, Real.rpow_pos_of_pos hn_pos (1 / 80 : ℝ)]))
    have hc2 : t ^ 2 ≤ 25600 * (n : ℝ) ^ (1 / 40 : ℝ) := by
      have hsq := pow_le_pow_left₀ ht_pos.le hc 2
      have hr : ((n : ℝ) ^ (1 / 80 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 40 : ℝ) := by
        rw [sq, ← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hsq, hr]
    have hd : (25600 : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hn_1000 (by norm_num : (0 : ℝ) ≤ 1 / 40)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((1000 : ℕ) : ℝ) * (1 / 40) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      exact le_trans (by norm_num) h
    have hr2 : (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) = (n : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hc2, hd, hr2, Real.rpow_pos_of_pos hn_pos (1 / 40 : ℝ)]
  have hn20_le : 2 * (n : ℝ) ^ (1 / 20 : ℝ) ≤ (n : ℝ) := by
    have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (19 / 20 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hn_1000 (by norm_num : (0 : ℝ) ≤ 19 / 20)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((1000 : ℕ) : ℝ) * (19 / 20) = ((950 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      exact le_trans (le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℕ)) (two_pow_mono_real (by omega))) h
    have hprod : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (19 / 20 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [h1, hprod, Real.rpow_pos_of_pos hn_pos (1 / 20 : ℝ)]
  have h2t_K : 2 * t ≤ K_real := by
    rw [le_div_iff₀ ht_pos]; nlinarith only [ht2_n20, hn20_le]
  have hK_ge1 : 1 ≤ K_real := by linarith only [h2t_K, ht_ge1000]
  have ht_le_n : t ≤ (n : ℝ) := by nlinarith only [ht2_n20, hn20_le, ht_ge1000]
  have ht_2560 : (2560 : ℝ) ≤ t := by
    have h3 : (2 : ℝ) ^ (410 : ℕ) ≤ t / 8 := hs_410.trans hs_hi
    have h2560 : (2560 : ℝ) ≤ (2 : ℝ) ^ (410 : ℕ) := le_trans (by norm_num : (2560 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ)) (two_pow_mono_real (by omega))
    have h2560_t : (2560 : ℝ) ≤ t / 8 := h2560.trans h3
    linarith only [h2560_t]
  exact ⟨ht_ge1000, hv_nn, hv_le_t4, hK_ge1, h2t_K, ht_le_n, ht_2560, ht2_n20⟩

set_option maxHeartbeats 800000 in
/-- Helper: Fourier `2^16`-th moment bound `≤ 2^(-2*t - 3*s)` from `pt`, `R_tot`, and `htarget`. -/
lemma global_fourier_moment_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut : ℕ} {s_real R_tot : ℝ}
    (hp_cut : p_cut ≤ n) (hn : N₀_global ≤ (n : ℝ)) (hs_lo : S₀_global ≤ s_real)
    (hs_hi : s_real ≤ logTwo (n : ℝ) / 8)
    (sched : BlockSchedule P n p_cut s_real)
    {G : ℕ → Finset ℕ} {p_law : Law}
    (pt : PreparationTrace (originalMixtures G) sched.d sched.g p_law)
    (R_all : ℕ → ℕ → ℝ)
    (hdisj_G : (↑(Icc 1 sched.g) : Set ℕ).PairwiseDisjoint G)
    (hG_spec : ∀ p ∈ Icc 1 sched.g,
      sched.L p * ((n : ℝ) / logTwo (n : ℝ)) / 2 ≤ ((G p).card : ℝ) ∧
      ((G p).card : ℝ) ≤ 2 * sched.L p * ((n : ℝ) / logTwo (n : ℝ)) ∧
      0 < (G p).card ∧ ∀ z ∈ G p, 0 < z)
    (hP_card_ge : (n : ℝ) / 2 ≤ ((sourceUnionOne sched.g G).card : ℝ))
    (hR_tot_nn : 0 ≤ R_tot) (hR_tot_le_t : R_tot ≤ logTwo (n : ℝ))
    (hR_nn : ∀ p ∈ Icc 1 sched.g, ∀ j ∈ Icc 1 (prepLevels sched.d p), 0 ≤ R_all p j)
    (hR_all_le_2R : (∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), R_all p j) ≤
      2 * R_tot * ((n : ℝ) / logTwo (n : ℝ)) ^ 2)
    (hrow_spec : ∀ h : ℕ, 96 ≤ 2 * h → ∀ tr ∈ pt.taggedRows h,
      tr.prep ∈ Icc 1 sched.g ∧ 1 ≤ tr.level ∧ tr.level ≤ prepLevels sched.d tr.prep ∧
      tr.data.rel = (n : ℝ) ^ (-1 / 5 : ℝ) ∧
      tr.data.err ≤ 2 * (n : ℝ) ^ (-12 : ℝ) ∧
      tr.data.eps ≤
        102400 * ((tr.level : ℝ) ^ 2 * ((n : ℝ) / logTwo (n : ℝ)) /
          (thetaLevel ((n : ℝ) / logTwo (n : ℝ)) (sched.L tr.prep)
              (canonWold ((n : ℝ) / logTwo (n : ℝ)) sched.L sched.d tr.prep tr.level) tr.level *
            sched.L tr.prep *
            canonWold ((n : ℝ) / logTwo (n : ℝ)) sched.L sched.d tr.prep tr.level)) *
          (R_all tr.prep tr.level / ((n : ℝ) / logTwo (n : ℝ)) ^ 2) +
        386 * (1 / (sched.L tr.prep) ^ 2 + (n : ℝ) ^ (-1 / 10 : ℝ)))
    (htarget : logTwo (n : ℝ) + logTwo (logTwo (n : ℝ)) + 4 * s_real + R_tot / 2 ≤
        ActivationBudget.target (sourceUnionOne sched.g G) (logTwo (n : ℝ)) ∨
      ActivationBudget.target (sourceUnionOne sched.g G) (logTwo (n : ℝ)) = 2 * logTwo (n : ℝ)) :
    (∫ q in Set.Icc (0 : ℝ) 1, ‖WeightedSinc.fourier p_law.w p_law.x q‖ ^ (2 ^ (15 + 1) : ℕ)) ≤
      (2 : ℝ) ^ (-2 * logTwo (n : ℝ) - 3 * s_real) := by
  set t := logTwo (n : ℝ)
  set v := logTwo t
  set K_real := (n : ℝ) / t
  have ⟨ht_ge1000, _, hv_le_t4, hK_ge1, _, ht_le_n, _, ht2_n20⟩ := global_log_bounds hn hs_lo hs_hi
  have ht_pos : 0 < t := by linarith only [ht_ge1000]
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hn_1000 : (2 : ℝ) ^ (1000 : ℕ) ≤ (n : ℝ) := N₀_global_ge_pow1000.trans hn
  have hs_410 : (2 : ℝ) ^ (410 : ℕ) ≤ s_real := S₀_global_ge_pow410.trans hs_lo
  have hs_pos : 0 < s_real := lt_of_lt_of_le (by positivity) hs_410
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set trows := pt.taggedRows (2 ^ 15)
  have hWold_pos : ∀ idx : Fin trows.length,
      0 < canonWold K_real sched.L sched.d (trows[idx.val].prep) (trows[idx.val].level) := by
    intro idx
    have hmem := hrow_spec (2 ^ 15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)
    have hp := hmem.1
    have hL1_pos := sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)
    have hLp_pos := sched_L_pos sched hs_pos _ hp
    unfold canonWold; split_ifs with h1 h2 h3 h4
    · exact div_pos (mul_pos hLp_pos hK_pos) (by norm_num)
    · exact lt_of_lt_of_le (mul_pos hK_pos (Real.rpow_pos_of_pos hLp_pos _)) (poolSize_ge K_real (sched.L _) _)
    · exact lt_of_lt_of_le (mul_pos hK_pos (Real.rpow_pos_of_pos hL1_pos _)) (poolSize_ge K_real (sched.L 1) (sched.d 1))
    · apply lt_min
      · exact lt_of_lt_of_le (mul_pos hK_pos (Real.rpow_pos_of_pos hLp_pos _)) (poolSize_ge K_real (sched.L _) _)
      · rw [h4]; exact lt_of_lt_of_le (mul_pos hK_pos (Real.rpow_pos_of_pos hL1_pos _)) (poolSize_ge K_real (sched.L 1) (sched.d 1))
    · apply lt_min
      · exact lt_of_lt_of_le (mul_pos hK_pos (Real.rpow_pos_of_pos hLp_pos _)) (poolSize_ge K_real (sched.L _) _)
      · have hp1 : trows[idx.val].prep - 1 ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hp).2; omega⟩
        exact lt_of_lt_of_le (mul_pos hK_pos (Real.rpow_pos_of_pos (sched_L_pos sched hs_pos _ hp1) _)) (poolSize_ge K_real (sched.L _) _)
  have hhd_ub : ∀ i ∈ Icc 1 sched.g,
      ((2 ^ 16 * 2 ^ sched.d i : ℕ) : ℝ) ≤ (2 : ℝ) ^ 72 * sched.L i * (Real.log (sched.L i) / Real.log 2) := by
    intro i hi
    have ⟨_, _, hub, _⟩ := canonD_specs (sched.L i) (sched_L_ge_pow100 sched hs_pos i hi)
    rw [← sched.hd_eq i hi] at hub; exact hub
  have hL_20 : ∀ i ∈ Icc 1 sched.g, (2 : ℝ) ^ 20 ≤ sched.L i := fun i hi =>
    le_trans (by norm_num) (sched_L_ge_pow100 sched hs_pos i hi)
  have hexp_eps := global_exponent_from_tagged_charges pt sched.L (n : ℝ) K_real 102400 386
    (fun idx => canonWold K_real sched.L sched.d trows[idx.val].prep trows[idx.val].level)
    (fun idx => R_all trows[idx.val].prep trows[idx.val].level)
    sched.hg_ge (le_trans (le_trans (by norm_num : (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ)) (two_pow_mono_real (by omega))) hn_1000) hK_ge1 (by norm_num) (by norm_num)
    hL_20 (fun i hi1 hig => sched.hscale i hi1 hig) hhd_ub hWold_pos
    (fun idx => by
      have hm := hrow_spec (2 ^ 15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)
      exact hR_nn _ hm.1 _ (mem_Icc.2 ⟨hm.2.1, hm.2.2.1⟩))
    (fun idx => by
      have hm := hrow_spec (2 ^ 15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)
      simpa [one_div, trows] using hm.2.2.2.2.2)
  have hexp_rel_aux := tagged_rows_err_sum pt sched.L (n : ℝ) sched.hg_ge
    (le_trans (one_le_pow₀ (by norm_num)) hn_1000) hL_20 (fun i hi1 hig => sched.hscale i hi1 hig) hhd_ub
  have hLg_ge : s_real / 128 ≤ sched.L sched.g := sched.hL_g_lb
  have hLg_pos : 0 < sched.L sched.g := lt_of_lt_of_le (by positivity) hLg_ge
  have hL1_le_t : sched.L 1 ≤ t := by
    have h1 := sched.hL_eq 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)
    have hN1 : (sched.N_block 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := sched.hN1_half; omega : sched.N_block 1 ≤ n)
    rw [h1, div_le_iff₀ hK_pos]
    have htk : t * K_real = (n : ℝ) := mul_div_cancel₀ _ ht_pos.ne'
    linarith only [hN1, htk]
  set u_g := Real.log (sched.L sched.g) / Real.log 2
  set u_1 := Real.log (sched.L 1) / Real.log 2
  have hLg_400 : (2 : ℝ) ^ (400 : ℕ) ≤ sched.L sched.g := by
    have h400 : (2 : ℝ) ^ (400 : ℕ) ≤ (2 : ℝ) ^ (410 : ℕ) / 128 := by
      rw [le_div_iff₀ (by norm_num), show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, ← pow_add]; exact two_pow_mono_real (by omega)
    exact h400.trans ((div_le_div_of_nonneg_right hs_410 (by norm_num)).trans hLg_ge)
  have hug_ge : (400 : ℝ) ≤ u_g := by
    have h2 := Real.log_le_log (by positivity) hLg_400; rw [Real.log_pow] at h2
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h2)
  set Cbig : ℝ := 256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ)
  have hCbig_ge : (2 : ℝ) ^ (90 : ℕ) ≤ Cbig := by
    dsimp only [Cbig]; linarith [abs_nonneg (absCExp 102400 386)]
  have hC_pos : 0 < Cbig := lt_of_lt_of_le (by positivity) hCbig_ge
  have hs_pow : (2 : ℝ) ^ (⌈Cbig⌉₊) ≤ s_real :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hs_lo)
  have hceil_ge7 : 7 ≤ ⌈Cbig⌉₊ := by
    have h1 : (7 : ℝ) ≤ Cbig := (show (7 : ℝ) ≤ (2 : ℝ) ^ (90 : ℕ) by norm_num).trans hCbig_ge
    exact_mod_cast h1.trans (Nat.le_ceil Cbig)
  have hug_ge_half : Cbig / 2 ≤ u_g := by
    have hLg_pow : (2 : ℝ) ^ (⌈Cbig⌉₊ - 7) ≤ sched.L sched.g := by
      have h2 : (2 : ℝ) ^ (⌈Cbig⌉₊ - 7) * 128 = (2 : ℝ) ^ (⌈Cbig⌉₊) := by
        rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, ← pow_add, Nat.sub_add_cancel hceil_ge7]
      linarith only [hs_pow, hLg_ge, h2]
    have h1 := Real.log_le_log (by positivity) hLg_pow; rw [Real.log_pow] at h1
    have h2 : ((⌈Cbig⌉₊ - 7 : ℕ) : ℝ) ≤ u_g := (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
    rw [Nat.cast_sub hceil_ge7] at h2; push_cast at h2
    linarith [Nat.le_ceil Cbig, h2, hCbig_ge, show (14 : ℝ) ≤ (2 : ℝ) ^ (90 : ℕ) by norm_num]
  have hCe_div_ug3 : |absCExp 102400 386| / u_g ^ 3 ≤ 1 / 128 := by
    have hCe_le_ug : 128 * |absCExp 102400 386| ≤ u_g := by
      dsimp only [Cbig] at hug_ge_half; linarith only [hug_ge_half, show (0 : ℝ) ≤ (2 : ℝ) ^ (90 : ℕ) by positivity]
    have hug_ge1 : (1 : ℝ) ≤ u_g := by linarith only [hug_ge]
    rw [div_le_iff₀ (by positivity)]
    have hsq : u_g ≤ u_g ^ 2 := by nlinarith only [hug_ge1]
    have : u_g ≤ u_g ^ 3 := by nlinarith only [hug_ge1, hsq]
    nlinarith only [hCe_le_ug, this]
  have hug_div_Lg : u_g / sched.L sched.g ≤ 1 / (2 ^ (85 : ℕ) * Cbig) := by
    have h1' : u_g ≤ 16 * (sched.L sched.g) ^ (1 / 4 : ℝ) := by
      have ha := logTwo_le_rpow (sched.L sched.g) (1 / 4) hLg_pos (by norm_num)
      have ⟨hl1, _⟩ := log2_bounds
      have hb : (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Real.log 2 := by linarith only [hl1]
      exact ha.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith only [hb, Real.rpow_pos_of_pos hLg_pos (1 / 4 : ℝ)]))
    have h2' : u_g ^ 2 ≤ 256 * (sched.L sched.g) ^ (1 / 2 : ℝ) := by
      have ha := pow_le_pow_left₀ (by linarith only [hug_ge]) h1' 2
      have hb : ((sched.L sched.g) ^ (1 / 4 : ℝ)) ^ 2 = (sched.L sched.g) ^ (1 / 2 : ℝ) := by
        rw [sq, ← Real.rpow_add hLg_pos]; norm_num
      nlinarith only [ha, hb]
    have h3' : (2 : ℝ) ^ (100 : ℕ) ≤ (sched.L sched.g) ^ (1 / 2 : ℝ) := by
      have ha := Real.rpow_le_rpow (by positivity) hLg_400 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((400 : ℕ) : ℝ) * (1 / 2) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ha
      exact le_trans (by norm_num) ha
    have hsq : (sched.L sched.g) ^ (1 / 2 : ℝ) * (sched.L sched.g) ^ (1 / 2 : ℝ) = sched.L sched.g := by
      rw [← Real.rpow_add hLg_pos]; norm_num
    have h4' : (2 : ℝ) ^ (86 : ℕ) * u_g ^ 2 ≤ sched.L sched.g := by
      have : (2 : ℝ) ^ (86 : ℕ) * 256 ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
      nlinarith only [h2', h3', hsq, this, Real.rpow_pos_of_pos hLg_pos (1 / 2 : ℝ)]
    have h5' : (2 : ℝ) ^ (85 : ℕ) * Cbig * u_g ≤ (2 : ℝ) ^ (86 : ℕ) * u_g ^ 2 := by
      nlinarith only [hug_ge_half, hug_ge]
    rw [div_le_div_iff₀ hLg_pos (by positivity)]; linarith only [h4', h5']
  have hL1_u1_n : sched.L 1 * u_1 * (n : ℝ) ^ (-1 / 10 : ℝ) ≤ 1 / Cbig := by
    have hn_1_20 : Cbig ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 : Cbig ^ (20 : ℕ) ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    have hu1_le : u_1 ≤ t := by
      have h1 := Real.log_le_log (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)) hL1_le_t
      have h2 : u_1 ≤ v := div_le_div_of_nonneg_right h1 hlog2.le
      linarith only [h2, hv_le_t4, ht_pos]
    have h1 : sched.L 1 * u_1 ≤ t ^ 2 := by
      nlinarith only [hL1_le_t, hu1_le, ht_pos, sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)]
    have h3 : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (-1 / 10 : ℝ) = (n : ℝ) ^ (-1 / 20 : ℝ) := by
      rw [← Real.rpow_add (lt_of_lt_of_le (by positivity) hn_1000)]; norm_num
    have h4 : (n : ℝ) ^ (-1 / 20 : ℝ) ≤ 1 / Cbig := by
      rw [show (-1 / 20 : ℝ) = -(1 / 20 : ℝ) by ring, Real.rpow_neg (by positivity), show (1 : ℝ) / Cbig = Cbig⁻¹ by ring]
      exact inv_anti₀ hC_pos hn_1_20
    calc sched.L 1 * u_1 * (n : ℝ) ^ (-1 / 10 : ℝ)
      _ ≤ (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (-1 / 10 : ℝ) := by gcongr; exact h1.trans ht2_n20
      _ = (n : ℝ) ^ (-1 / 20 : ℝ) := h3
      _ ≤ 1 / Cbig := h4
  have hrej_sum : (∑ i : Fin (pt.tree.rows (2 ^ 15)).length,
      (((pt.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) * ((pt.tree.rows (2 ^ 15))[i.val]).eps) +
      (∑ i : Fin (pt.tree.rows (2 ^ 15)).length,
        (((pt.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) * ((pt.tree.rows (2 ^ 15))[i.val]).rel) ≤
      ((1 : ℝ) / 8) * (R_tot + 1) * Real.log 2 := by
    have hsum_R_idx : (∑ idx : Fin trows.length, R_all trows[idx.val].prep trows[idx.val].level) / K_real ^ 2 ≤
        2 * R_tot :=
      (div_le_iff₀ (by positivity)).2 ((taggedRows_sum_R_le pt (2 ^ 15) R_all hR_nn).trans hR_all_le_2R)
    have heps_sum_le : (∑ i : Fin (pt.tree.rows (2 ^ 15)).length,
        (((pt.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) * ((pt.tree.rows (2 ^ 15))[i.val]).eps) ≤
        ((1 : ℝ) / 16) * (R_tot + 1) * Real.log 2 := by
      have hfin_eq : (∑ i : Fin (pt.tree.rows (2 ^ 15)).length,
          (((pt.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) * ((pt.tree.rows (2 ^ 15))[i.val]).eps) =
          ((pt.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum :=
        (list_sum_rows (pt.tree.rows (2 ^ 15)) (fun r => (r.exponent : ℝ) * r.eps)).symm
      rw [hfin_eq]
      have hpos_br : 0 ≤ (1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_all trows[idx.val].prep trows[idx.val].level) / K_real ^ 2) +
          u_g / sched.L sched.g + sched.L 1 * u_1 * (n : ℝ) ^ (-1 / 10 : ℝ) := by
        have h1 : 0 ≤ (∑ idx : Fin trows.length, R_all trows[idx.val].prep trows[idx.val].level) :=
          Finset.sum_nonneg fun idx _ => by
            have hm := hrow_spec (2 ^ 15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)
            exact hR_nn _ hm.1 _ (mem_Icc.2 ⟨hm.2.1, hm.2.2.1⟩)
        have hL1_100 := sched_L_ge_pow100 sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)
        have hu1_nn : 0 ≤ u_1 := div_nonneg (Real.log_nonneg (le_trans (by norm_num) hL1_100)) hlog2.le
        have hug_nn : 0 ≤ u_g := by linarith only [hug_ge]
        have hL1_nn : 0 ≤ sched.L 1 := (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le
        positivity
      have hCe_abs : absCExp 102400 386 *
          ((1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_all trows[idx.val].prep trows[idx.val].level) / K_real ^ 2) +
            u_g / sched.L sched.g + sched.L 1 * u_1 * (n : ℝ) ^ (-1 / 10 : ℝ)) ≤
          |absCExp 102400 386| * ((1 / u_g ^ 3) * (2 * R_tot) + 1 / (2 ^ (85 : ℕ) * Cbig) + 1 / Cbig) := by
        calc absCExp 102400 386 * _
          _ ≤ |absCExp 102400 386| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) hpos_br
          _ ≤ |absCExp 102400 386| * ((1 / u_g ^ 3) * (2 * R_tot) + 1 / (2 ^ (85 : ℕ) * Cbig) + 1 / Cbig) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have h1 : (1 / u_g ^ 3) * ((∑ idx : Fin trows.length, R_all trows[idx.val].prep trows[idx.val].level) / K_real ^ 2) ≤
                  (1 / u_g ^ 3) * (2 * R_tot) := mul_le_mul_of_nonneg_left hsum_R_idx (by positivity)
              linarith only [h1, hug_div_Lg, hL1_u1_n]
      have hterm1 : |absCExp 102400 386| * ((1 / u_g ^ 3) * (2 * R_tot)) ≤ (1 / 64 : ℝ) * R_tot := by
        have : |absCExp 102400 386| * ((1 / u_g ^ 3) * (2 * R_tot)) = (|absCExp 102400 386| / u_g ^ 3) * (2 * R_tot) := by ring
        rw [this]; nlinarith only [hCe_div_ug3, hR_tot_nn]
      have hterm2 : |absCExp 102400 386| * (1 / (2 ^ (85 : ℕ) * Cbig) + 1 / Cbig) ≤ 1 / 64 := by
        have h1 : |absCExp 102400 386| / Cbig ≤ 1 / 256 := by
          rw [div_le_iff₀ hC_pos]; dsimp only [Cbig]
          linarith only [show (0 : ℝ) ≤ (2 : ℝ) ^ (90 : ℕ) by positivity]
        have h2 : 1 / (2 ^ (85 : ℕ) * Cbig) ≤ 1 / Cbig :=
          div_le_div_of_nonneg_left (by norm_num) hC_pos (by nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (85 : ℕ) by norm_num])
        have h3 := mul_le_mul_of_nonneg_left (by linarith only [h2] : 1 / (2 ^ (85 : ℕ) * Cbig) + 1 / Cbig ≤ 2 * (1 / Cbig)) (abs_nonneg (absCExp 102400 386))
        have h4 : |absCExp 102400 386| * (2 * (1 / Cbig)) = 2 * (|absCExp 102400 386| / Cbig) := by ring
        linarith only [h3, h4, h1]
      have hcomb : 16 * Real.log 2 * ((pt.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum ≤
          (1 / 64 : ℝ) * (R_tot + 1) := by
        have h0 : |absCExp 102400 386| * ((1 / u_g ^ 3) * (2 * R_tot) + 1 / (2 ^ (85 : ℕ) * Cbig) + 1 / Cbig) =
            |absCExp 102400 386| * ((1 / u_g ^ 3) * (2 * R_tot)) +
            |absCExp 102400 386| * (1 / (2 ^ (85 : ℕ) * Cbig) + 1 / Cbig) := by ring
        linarith only [hexp_eps, hCe_abs, h0, hterm1, hterm2]
      have ⟨hl1, _⟩ := log2_bounds
      have hlog2_sq : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith only [hl1]
      have hgoal_mul : 16 * Real.log 2 * ((pt.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum ≤
          16 * Real.log 2 * (((1 : ℝ) / 16) * (R_tot + 1) * Real.log 2) := by
        have : 16 * Real.log 2 * (((1 : ℝ) / 16) * (R_tot + 1) * Real.log 2) = (R_tot + 1) * (Real.log 2) ^ 2 := by ring
        have h2 : (1 / 4 : ℝ) * (R_tot + 1) ≤ (R_tot + 1) * (Real.log 2) ^ 2 := by nlinarith only [hlog2_sq, hR_tot_nn]
        rw [this]; exact hcomb.trans ((by linarith only [hR_tot_nn] : (1 / 64 : ℝ) * (R_tot + 1) ≤ (1 / 4 : ℝ) * (R_tot + 1)).trans h2)
      exact le_of_mul_le_mul_left hgoal_mul (by positivity)
    have hrel_sum_le : (∑ i : Fin (pt.tree.rows (2 ^ 15)).length,
        (((pt.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) * ((pt.tree.rows (2 ^ 15))[i.val]).rel) ≤
        ((1 : ℝ) / 16) * (R_tot + 1) * Real.log 2 := by
      have hfin_eq : (∑ i : Fin (pt.tree.rows (2 ^ 15)).length,
          (((pt.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) * ((pt.tree.rows (2 ^ 15))[i.val]).rel) =
          ∑ idx : Fin trows.length, (trows[idx.val].data.exponent : ℝ) * trows[idx.val].data.rel := by
        rw [← list_sum_rows (pt.tree.rows (2 ^ 15)) (fun r => (r.exponent : ℝ) * r.rel),
            ← list_sum_rows trows (fun tr => (tr.data.exponent : ℝ) * tr.data.rel),
            ← pt.tagged_rows (2 ^ 15), List.map_map]; rfl
      rw [hfin_eq]
      have hle_err : (∑ idx : Fin trows.length, (trows[idx.val].data.exponent : ℝ) * trows[idx.val].data.rel) ≤
          ∑ idx : Fin trows.length,
            (trows[idx.val].data.exponent : ℝ) * (1 / (sched.L trows[idx.val].prep) ^ 2 + (n : ℝ) ^ (-1 / 10 : ℝ)) := by
        apply Finset.sum_le_sum; intro idx _
        have hm := hrow_spec (2 ^ 15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)
        rw [hm.2.2.2.1]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have h1 : (n : ℝ) ^ (-1 / 5 : ℝ) ≤ (n : ℝ) ^ (-1 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_trans (one_le_pow₀ (by norm_num)) hn_1000) (by norm_num)
        linarith only [h1, show (0 : ℝ) ≤ 1 / (sched.L trows[idx.val].prep) ^ 2 by positivity]
      have hsqrt_lb : (1 / 10 : ℝ) ≤ 1 - Real.sqrt (2 / 3) := by
        have h1 : Real.sqrt (2 / 3) ≤ 9 / 10 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith only [h1]
      have htermA : (u_g / sched.L sched.g) / (1 - Real.sqrt (2 / 3)) ≤ 10 / (2 ^ (85 : ℕ) * Cbig) := by
        calc (u_g / sched.L sched.g) / (1 - Real.sqrt (2 / 3))
          _ ≤ (1 / (2 ^ (85 : ℕ) * Cbig)) / (1 / 10) := div_le_div₀ (by positivity) hug_div_Lg (by norm_num) hsqrt_lb
          _ = 10 / (2 ^ (85 : ℕ) * Cbig) := by ring
      have htermB : 3 * sched.L 1 * u_1 * (n : ℝ) ^ (-1 / 10 : ℝ) ≤ 3 / Cbig := by
        calc 3 * sched.L 1 * u_1 * (n : ℝ) ^ (-1 / 10 : ℝ) = 3 * (sched.L 1 * u_1 * (n : ℝ) ^ (-1 / 10 : ℝ)) := by ring
          _ ≤ 3 * (1 / Cbig) := by linarith only [hL1_u1_n]
          _ = 3 / Cbig := by ring
      have h1 : 10 / (2 ^ (85 : ℕ) * Cbig) ≤ 1 / Cbig := by
        rw [div_le_div_iff₀ (by positivity) hC_pos]
        nlinarith only [hC_pos, show (10 : ℝ) ≤ (2 : ℝ) ^ (85 : ℕ) by norm_num]
      have h2 : (2 : ℝ) ^ (74 : ℕ) * (4 / Cbig) ≤ (2 : ℝ) ^ (74 : ℕ) * (4 / (2 : ℝ) ^ (90 : ℕ)) := by gcongr
      have h3 : (2 : ℝ) ^ (74 : ℕ) * (4 / (2 : ℝ) ^ (90 : ℕ)) ≤ 1 / 100 := by norm_num
      have ⟨hl1, _⟩ := log2_bounds
      have h4 : (1 / 100 : ℝ) ≤ ((1 : ℝ) / 16) * (R_tot + 1) * Real.log 2 := by nlinarith only [hl1, hR_tot_nn]
      have h13 : (1 : ℝ) / Cbig + 3 / Cbig = 4 / Cbig := by ring
      have hmul_ab : (2 : ℝ) ^ (74 : ℕ) * ((u_g / sched.L sched.g) / (1 - Real.sqrt (2 / 3)) +
          3 * sched.L 1 * u_1 * (n : ℝ) ^ (-1 / 10 : ℝ)) ≤ (2 : ℝ) ^ (74 : ℕ) * (4 / Cbig) :=
        mul_le_mul_of_nonneg_left (by linarith only [htermA, h1, htermB, h13]) (by positivity)
      exact hle_err.trans (hexp_rel_aux.trans (by linarith only [hmul_ab, h2, h3, h4]))
    linarith only [heps_sum_le, hrel_sum_le]
  have hcount : ((pt.tree.rows (2 ^ 15)).length : ℝ) ≤ (n : ℝ) ^ 4 / 2 := by
    have hlen_le := pt.tree_rows_length_le (2 ^ 15)
    have hsum_le : (∑ i ∈ Icc 1 sched.g, (prepLevels sched.d i : ℝ)) ≤ (sched.g : ℝ) * (4 * t) := by
      calc _ ≤ ∑ _i ∈ Icc 1 sched.g, (4 * t) := by
            apply Finset.sum_le_sum; intro i hi
            have hLi_le : sched.L i ≤ sched.L 1 := by
              have hi1 := (mem_Icc.1 hi).1; have hig := (mem_Icc.1 hi).2
              clear hi
              induction i with
              | zero => omega
              | succ m ihm =>
                by_cases hm0 : m = 0
                · subst hm0; exact le_rfl
                · have h1 := ihm (by omega) (by omega)
                  have h2 := sched.hscale m (by omega) (by omega)
                  linarith only [h1, h2, sched_L_pos sched hs_pos (m + 1) (mem_Icc.2 ⟨by omega, hig⟩)]
            have hLi_100 := sched_L_ge_pow100 sched hs_pos i hi
            have ⟨_, _, _, hdi_ub⟩ := canonD_specs (sched.L i) hLi_100
            rw [← sched.hd_eq i hi] at hdi_ub
            have hlog_le : Real.log (sched.L i) / Real.log 2 ≤ t := by
              have h1 := Real.log_le_log (sched_L_pos sched hs_pos i hi) (hLi_le.trans hL1_le_t)
              have h2 : Real.log (sched.L i) / Real.log 2 ≤ v := div_le_div_of_nonneg_right h1 hlog2.le
              linarith only [h2, hv_le_t4, ht_pos]
            unfold prepLevels; split_ifs
            · linarith only [hdi_ub, hlog_le, ht_ge1000]
            · push_cast; linarith only [hdi_ub, hlog_le, ht_ge1000]
        _ = (sched.g : ℝ) * (4 * t) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hg_le_n : (sched.g : ℝ) ≤ (n : ℝ) := by
      have h1 : sched.g ≤ ∑ p ∈ Icc 1 sched.g, sched.N_block p := by
        calc sched.g = ∑ _p ∈ Icc 1 sched.g, 1 := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]; simp
          _ ≤ ∑ p ∈ Icc 1 sched.g, sched.N_block p := Finset.sum_le_sum fun p hp => by
              have hLp := sched_L_ge_pow100 sched hs_pos p hp
              have hN : (sched.N_block p : ℝ) = sched.L p * K_real := by
                rw [sched.hL_eq p hp, div_mul_cancel₀ _ hK_pos.ne']
              have : (1 : ℝ) ≤ (sched.N_block p : ℝ) := by nlinarith only [hN, hLp, hK_ge1, show (1 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num]
              exact_mod_cast this
      have h2 : ∑ p ∈ Icc 1 sched.g, sched.N_block p ≤ n := by
        have h3 := sched.hN_sum
        have h4 : (availGates P (↑n / logTwo ↑n) sched.D p_cut).card ≤ n := by
          unfold availGates; exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
        omega
      exact_mod_cast h1.trans h2
    have hlen_r : ((pt.tree.rows (2 ^ 15)).length : ℝ) ≤ (sched.g : ℝ) * (4 * t) :=
      (by exact_mod_cast hlen_le : ((pt.tree.rows (2 ^ 15)).length : ℝ) ≤ ∑ i ∈ Icc 1 sched.g, (prepLevels sched.d i : ℝ)).trans hsum_le
    have h4n2 : (sched.g : ℝ) * (4 * t) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hg_le_n, ht_le_n, ht_pos]
    have hn_ge8 : (8 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h8 : (8 : ℝ) ≤ (n : ℝ) := (le_trans (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ)) (two_pow_mono_real (by omega))).trans hn_1000
      nlinarith only [h8]
    have h4n4 : 4 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 / 2 := by
      have hsq : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) * ((n : ℝ) ^ 2) := by ring
      nlinarith only [hn_ge8, hsq, show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
    exact hlen_r.trans (h4n2.trans h4n4)
  have herror : ∀ row ∈ pt.tree.rows (2 ^ 15), row.err ≤ 2 * (n : ℝ) ^ (-12 : ℝ) := by
    intro row hrow
    rw [← pt.tagged_rows (2 ^ 15)] at hrow
    obtain ⟨tr, htr, rfl⟩ := List.mem_map.1 hrow
    exact (hrow_spec (2 ^ 15) (by norm_num) tr htr).2.2.2.2.1
  have hrf := rolling_fourier_H_integral pt sched.L (n : ℝ)
    (by simpa [indices] using hdisj_G)
    (le_trans (le_trans (by norm_num) (two_pow_mono_real (by omega : 20 ≤ 1000))) hn_1000) hP_card_ge
    (fun z hz => by obtain ⟨p, hp, hzp⟩ := mem_biUnion.1 hz; exact (hG_spec p hp).2.2.2 z hzp)
    (le_trans (by norm_num) (sched_L_ge_pow100 sched hs_pos sched.g (mem_Icc.2 ⟨sched.hg_ge, le_rfl⟩)))
    (fun i hi1 hig => sched.hscale i hi1 hig)
    (fun i hi => ⟨(hG_spec i hi).1, (hG_spec i hi).2.1⟩)
    (fun i hi => by
      have ⟨_, hlb, _, _⟩ := canonD_specs (sched.L i) (sched_L_ge_pow100 sched hs_pos i hi)
      rw [← sched.hd_eq i hi] at hlb; exact hlb)
    (fun i hi => (hG_spec i hi).2.2.1)
    R_tot (1 / 8) hR_tot_nn (by norm_num) hcount herror hrej_sum
  have hn_eq_2t : (n : ℝ) = (2 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * t = Real.log (n : ℝ) := mul_div_cancel₀ _ hlog2.ne'
    rw [this, Real.exp_log (lt_of_lt_of_le (by positivity) hn_1000)]
  have ha_le : t / ((sourceUnionOne sched.g G).card : ℝ) ≤ (2 : ℝ) ^ (v + 1 - t) := by
    have ht_eq_2v : t = (2 : ℝ) ^ v := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : Real.log 2 * v = Real.log t := mul_div_cancel₀ _ hlog2.ne'
      rw [this, Real.exp_log ht_pos]
    calc t / ((sourceUnionOne sched.g G).card : ℝ)
      _ ≤ t / ((n : ℝ) / 2) := div_le_div_of_nonneg_left ht_pos.le (div_pos (lt_of_lt_of_le (by positivity) hn_1000) (by norm_num)) hP_card_ge
      _ = (2 : ℝ) ^ v * (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
          rw [← ht_eq_2v, ← hn_eq_2t, Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (v + 1 - t) := by
          rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hn8_eq : (n : ℝ) ^ (-8 : ℝ) = (2 : ℝ) ^ (-8 * t) := by
    rw [hn_eq_2t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have hstfb := second_term_fourier_bound t v s_real R_tot
    (ActivationBudget.target (sourceUnionOne sched.g G) t)
    ((1 / 8 : ℝ) * (R_tot + 1))
    (t / ((sourceUnionOne sched.g G).card : ℝ))
    (by linarith only [ht_ge1000]) hv_le_t4
    (le_trans (le_trans (by norm_num) (two_pow_mono_real (by omega : 20 ≤ 410))) hs_410) hs_hi hR_tot_nn hR_tot_le_t
    (by linarith) (by positivity) ha_le htarget
  rw [hn8_eq] at hrf
  exact hrf.trans hstfb

set_option maxHeartbeats 800000 in
/-- Global Chapter 5 Rolling Fourier theorem: from the original asymptotic regime and doubling cut,
produces a genuine retained level on an actual reachable state `s_end : Reach P p_cut` satisfying
all three inputs of `TerminalRetained.rolling_terminal_obstruction`. -/
theorem global_rolling_fourier_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound r p_cut : ℕ} {s_real : ℝ}
    (valid : P.Valid bound n) (hp_cut : p_cut ≤ n)
    (hn : N₀_global ≤ (n : ℝ)) (hs_lo : S₀_global ≤ s_real)
    (hs_hi : s_real ≤ logTwo n / 8)
    (hr_budget : r + ∑ j ∈ range n, P.loss ⊤ j ≤ CutRanks.totalCost n)
    (hp_cut_eq : p_cut = n - ⌊s_real * ((n : ℝ) / logTwo n)⌋₊)
    (ha_lo : 8 * s_real ≤
      (logTwo n - logTwo (logTwo n) -
        ((CutRanks.totalCost n - r : ℕ) : ℝ) / ((n : ℝ) / logTwo n) ^ 2) +
      ((CutRanks.totalCost n - r - ∑ j ∈ range p_cut, P.loss ⊤ j : ℕ) : ℝ) /
        ((n : ℝ) / logTwo n) ^ 2)
    (sched : BlockSchedule P n p_cut s_real)
    (s₀ : Reach P 0) :
    let t := logTwo (n : ℝ)
    let K_real := (n : ℝ) / t
    ∃ (s_end : Reach P p_cut) (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (S : Finset A) (x_out : A → ℕ),
      0 < S.card ∧
      (∀ a ∈ S, x_out a ∈ s_end.val) ∧
      (∀ L : Finset ℤ, L.card ≤ ⌈128 * K_real⌉₊ →
        setMass (retainedWeight S) (fun a => (x_out a : ℤ)) L ≤ (1 : ℝ) / 8) ∧
      (∀ v : ℤ, OriginalOuter.atom (prodWeight (retainedWeight S) (retainedWeight S))
        (fun ij => (x_out ij.1 : ℤ) + (x_out ij.2 : ℤ)) v ≤
        1 / (K_real * (sched.L sched.g) ^ (9 / 10 : ℝ))) ∧
      (∫ q in Set.Icc (0 : ℝ) 1,
        ‖WeightedSinc.fourier (retainedWeight S) (fun a => (x_out a : ℤ)) q‖ ^ (2 ^ (15 + 1) : ℕ)) ≤
        (2 : ℝ) ^ (-2 * t - 3 * s_real) := by
  classical
  intro t K_real
  set v := logTwo t
  have hn_sched : N₀_sched ≤ (n : ℝ) := N₀_global_ge_sched.trans hn
  have hn_1000 : (2 : ℝ) ^ (1000 : ℕ) ≤ (n : ℝ) := N₀_global_ge_pow1000.trans hn
  have hs_410 : (2 : ℝ) ^ (410 : ℕ) ≤ s_real := S₀_global_ge_pow410.trans hs_lo
  have hs_pos : 0 < s_real := lt_of_lt_of_le (by positivity) hs_410
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨ht_ge1000, hv_nn, _, hK_ge1, h2t_K, _, ht_2560, _⟩ := global_log_bounds hn hs_lo hs_hi
  have ht_pos : 0 < t := by linarith only [ht_ge1000]
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hD_le : (sched.D : ℝ) ≤ 128 * K_real + 2 := by
    rw [sched.hD_eq]; push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 128 * K_real)]
  -- 1. Interleaved replay across Blocks 1..g
  obtain ⟨act, G, idx, H_hold, M_cur, M_law, r_g, pt, posSets, R_all,
      hpos_spec, hact_isSome, hdisj_idx, hdisj_H, hunion_ord, hH_card, hG_spec,
      hdisj_G, hG_card_n, hM_cur, hr_card, hx_out_ex, _, hsmall_g, _, hself_g,
      hR_nn, hR_tot_raw, hdef_dich, hrow_spec⟩ :=
    interleaved_replay_prefix_v4 valid hp_cut hn_sched hs_pos sched s₀ sched.hg_ge le_rfl
  simp only [lt_irrefl, ↓reduceIte] at hdisj_idx hdisj_H hunion_ord hG_spec hdisj_G hG_card_n
  set end_pos := sched.b_end (sched.g + 1)
  have hend_le_pcut : end_pos ≤ p_cut := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.2
  let hs_end_b := replayPrefix valid s₀ act end_pos (by omega)
  let s_tail := replayOrd valid hs_end_b (p_cut - end_pos) (by omega)
  let s_pcut : Reach P p_cut :=
    ⟨s_tail.val, by simpa only [show 0 + end_pos + (p_cut - end_pos) = p_cut by omega] using s_tail.property⟩
  have hs_end_sub_pcut : hs_end_b.val ⊆ s_pcut.val := replayOrd_mono valid hs_end_b (p_cut - end_pos) (by omega)
  -- 2. Global Sample P_all and Barriers
  obtain ⟨P_all, hPall_s, hPall_img, hPall_ord, hPall_c_le, hPall_diff_eq, hbarrier_part⟩ :=
    build_global_sample_v4 valid hp_cut sched s₀ act G idx H_hold hunion_ord (fun p hp => (hG_spec p hp).1)
  -- 3. R_ord_avail, R_ord_other, R_tot
  set ord_range := (range end_pos).filter (fun u => act u = none)
  have hs_all_sub_ord_range : P_all.s ⊆ ord_range := fun u hu => by
    have h := hPall_ord u hu; exact mem_filter.2 ⟨mem_range.2 h.2.1, h.2.2⟩
  set R_ord_avail := (∑ u ∈ P_all.s, routeOrdinaryLoss valid s₀ act u) / K_real ^ 2
  set R_ord_other := (∑ u ∈ ord_range \ P_all.s, routeOrdinaryLoss valid s₀ act u) / K_real ^ 2
  set R_tot := R_ord_avail + R_ord_other / 2
  have hR_avail_nn : 0 ≤ R_ord_avail := div_nonneg (sum_nonneg fun u _ => routeOrdinaryLoss_nonneg valid s₀ act u) (by positivity)
  have hR_other_nn : 0 ≤ R_ord_other := div_nonneg (sum_nonneg fun u _ => routeOrdinaryLoss_nonneg valid s₀ act u) (by positivity)
  have hR_tot_nn : 0 ≤ R_tot := by dsimp only [R_tot]; linarith only [hR_avail_nn, hR_other_nn]
  have hord_range_split : (∑ u ∈ ord_range, routeOrdinaryLoss valid s₀ act u) =
      (R_ord_avail + R_ord_other) * K_real ^ 2 := by
    have h1 : (∑ u ∈ ord_range, routeOrdinaryLoss valid s₀ act u) =
        (∑ u ∈ P_all.s, routeOrdinaryLoss valid s₀ act u) +
        (∑ u ∈ ord_range \ P_all.s, routeOrdinaryLoss valid s₀ act u) :=
      (Finset.sum_sdiff hs_all_sub_ord_range).symm.trans (add_comm _ _)
    rw [h1]; dsimp only [R_ord_avail, R_ord_other]; field_simp [hK_pos.ne']
  have hR_all_le_2R : (∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), R_all p j) ≤
      2 * R_tot * K_real ^ 2 := by
    have h1 : (R_ord_avail + R_ord_other) * K_real ^ 2 ≤ 2 * R_tot * K_real ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [R_tot]; linarith only [hR_avail_nn]) (by positivity)
    exact hR_tot_raw.trans (by rw [hord_range_split]; exact h1)
  have hloss_cut : (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) / K_real ^ 2 ≤ t - v - 8 * s_real := by
    have hsub_le : ∑ j ∈ range p_cut, P.loss ⊤ j ≤ CutRanks.totalCost n - r :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono hp_cut)).trans (by omega)
    have hcast : ((CutRanks.totalCost n - r - ∑ j ∈ range p_cut, P.loss ⊤ j : ℕ) : ℝ) =
        ((CutRanks.totalCost n - r : ℕ) : ℝ) - ∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ) := by
      rw [Nat.cast_sub hsub_le, Nat.cast_sum]
    rw [hcast] at ha_lo
    have : ((CutRanks.totalCost n - r : ℕ) : ℝ) / K_real ^ 2 -
        (((CutRanks.totalCost n - r : ℕ) : ℝ) - ∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) / K_real ^ 2 =
        (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) / K_real ^ 2 := by ring
    linarith only [ha_lo, this]
  have hR_tot_le_t : R_tot ≤ t := by
    have hsum_le_loss : (∑ u ∈ ord_range, routeOrdinaryLoss valid s₀ act u) ≤
        ∑ u ∈ range p_cut, (P.loss ⊤ u : ℝ) := by
      calc (∑ u ∈ ord_range, routeOrdinaryLoss valid s₀ act u)
        _ ≤ ∑ u ∈ ord_range, (P.loss ⊤ u : ℝ) := by
            apply Finset.sum_le_sum; intro u hu
            have hu_lt : 0 + u < n := by have := mem_range.1 (mem_filter.1 hu).1; omega
            dsimp only [routeOrdinaryLoss]; simp only [hu_lt, ↓reduceDIte]
            simpa only [Nat.zero_add] using (Nat.cast_le (α := ℝ)).2 (Nat.sub_le (P.loss ⊤ (0 + u)) _)
        _ ≤ ∑ u ∈ range p_cut, (P.loss ⊤ u : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro u hu; exact mem_range.2 (by have := mem_range.1 (mem_filter.1 hu).1; omega)
            · intro _ _ _; exact Nat.cast_nonneg _
    have hloss_le_t : (∑ u ∈ range p_cut, (P.loss ⊤ u : ℝ)) ≤ t * K_real ^ 2 :=
      (div_le_iff₀ (by positivity)).1 (by linarith only [hloss_cut, hv_nn, hs_pos])
    have h1 : R_tot * K_real ^ 2 ≤ (R_ord_avail + R_ord_other) * K_real ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [R_tot]; linarith only [hR_other_nn]) (by positivity)
    exact le_of_mul_le_mul_right (h1.trans (by rw [← hord_range_split]; exact hsum_le_loss.trans hloss_le_t)) (by positivity)
  -- 4. Sampling charge J_tot and max deficient scale Z
  let isDefPrep : ℕ → Prop := fun p =>
    ∃ j0 < prepLevels sched.d p,
      isDeficient P (availGates P K_real (sched.w_start p j0) (sched.w_end p j0)) K_real
        (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p (j0 + 1)) (j0 + 1))
  let defPrepsLT : Finset ℕ := (Icc 1 (sched.g - 1)).filter isDefPrep
  let Z : ℝ := if hne : defPrepsLT.Nonempty then max (5 * s_real) (defPrepsLT.sup' hne sched.L) else 5 * s_real
  have hZ_ge_5s : 5 * s_real ≤ Z := by
    dsimp only [Z]; split_ifs with hne; exact le_max_left _ _; exact le_rfl
  have hZ_ge1 : 1 ≤ Z := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (410 : ℕ) := one_le_pow₀ (by norm_num)
    have h1s : (1 : ℝ) ≤ s_real := h1.trans hs_410
    linarith only [h1s, hZ_ge_5s]
  have hZ_ge_def : ∀ p ∈ Icc 1 sched.g, isDefPrep p → sched.L p ≤ Z := by
    intro p hp hdp
    by_cases hpg : p = sched.g
    · subst hpg; exact (sched_Lg_le_five_s hn_sched hs_pos sched).trans hZ_ge_5s
    · have hp_mem : p ∈ defPrepsLT := mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩, hdp⟩
      have hne : defPrepsLT.Nonempty := ⟨p, hp_mem⟩
      dsimp only [Z]; simp only [hne, ↓reduceDIte]
      exact (Finset.le_sup' sched.L hp_mem).trans (le_max_right _ _)
  let J_good : ℕ → ℝ := fun p =>
    if isDefPrep p then 0
    else ∑ j ∈ Icc 1 (prepLevels sched.d p),
      thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j *
        ((poolSize K_real (sched.L p) j : ℝ) / K_real)
  let J_def : ℕ → ℝ := fun p =>
    if isDefPrep p then
      2 * (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) / K_real
    else 0
  set J_tot : ℝ := ∑ p ∈ Icc 1 sched.g, (J_good p + J_def p)
  have hJ_tot_le : J_tot ≤ absCJ * (1 + Z ^ (1 / 20 : ℝ)) := by
    apply total_sampling_charge_bound_abs K_real Z sched.g sched.L sched.d J_good J_def
      hK_ge1 hZ_ge1
      (fun p hp => le_trans (by norm_num) (sched_L_ge_pow100 sched hs_pos p hp))
      (fun p hp1 hpg => sched.hscale p hp1 hpg)
    · intro p hp; dsimp only [J_good]; split_ifs
      · have hLp_pos := sched_L_pos sched hs_pos p hp
        have hLp_ge2 : (2 : ℝ) ≤ sched.L p := le_trans (by norm_num) (sched_L_ge_pow100 sched hs_pos p hp)
        have hu_nn : 0 ≤ Real.log (sched.L p) / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
        positivity
      · exact good_prep_sampling_charge_le hn_sched hs_pos sched hp
    · intro p hp hgt; dsimp only [J_def]; split_ifs with hdp
      · exact absurd (hZ_ge_def p hp hdp) (not_le.2 hgt)
      · exact le_rfl
    · intro p hp _; dsimp only [J_def]; split_ifs
      · exact def_prep_sampling_charge_le hn_sched hs_pos sched hp
      · have hLp_pos := sched_L_pos sched hs_pos p hp; positivity
  -- 5. Equation (5)
  have hPall_sub_pcut : P_all.s ⊆ range p_cut := fun u hu => mem_range.2 (by have := (hPall_ord u hu).2.1; omega)
  have hcard_le_n : P_all.s.card ≤ n := (Finset.card_le_card hPall_sub_pcut).trans (by rw [Finset.card_range]; exact hp_cut)
  have heq5 : t + v + 5 * s_real + R_tot - J_tot - 600 ≤
      2 * (P_all.s.card : ℝ) / K_real - (∑ i ∈ P_all.s, (P_all.c i + 2)) / K_real ^ 2 := by
    have hpcut_K : (p_cut : ℝ) / K_real ≥ t - s_real := by
      have hfl : (⌊s_real * K_real⌋₊ : ℝ) ≤ s_real * K_real := Nat.floor_le (by positivity)
      have hle_n : ⌊s_real * K_real⌋₊ ≤ n := by
        have htk : t * K_real = (n : ℝ) := mul_div_cancel₀ _ ht_pos.ne'
        have h1 : s_real * K_real ≤ (n : ℝ) := by nlinarith only [hs_hi, ht_pos, hK_pos, htk]
        exact_mod_cast hfl.trans h1
      have hcast : (p_cut : ℝ) = (n : ℝ) - (⌊s_real * K_real⌋₊ : ℝ) := by rw [hp_cut_eq, Nat.cast_sub hle_n]
      have hnk : (n : ℝ) / K_real = t := by dsimp only [K_real]; field_simp [ht_pos.ne', (lt_of_lt_of_le (by positivity) hn_1000).ne']
      rw [hcast, sub_div, hnk]
      have : (⌊s_real * K_real⌋₊ : ℝ) / K_real ≤ s_real := (div_le_iff₀ hK_pos).2 hfl
      linarith only [this]
    have hbase_cut : t + v + 6 * s_real ≤
        (2 * (p_cut : ℝ) * K_real - ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ)) / K_real ^ 2 := by
      have : (2 * (p_cut : ℝ) * K_real - ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ)) / K_real ^ 2 =
          2 * ((p_cut : ℝ) / K_real) - (∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ)) / K_real ^ 2 := by field_simp [hK_pos.ne']
      rw [this]; linarith only [hpcut_K, hloss_cut]
    have hdiff_id : (2 * (p_cut : ℝ) * K_real - ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ)) -
        (2 * (P_all.s.card : ℝ) * K_real - ∑ i ∈ P_all.s, P_all.c i) + R_tot * K_real ^ 2 =
        (∑ i ∈ range p_cut \ P_all.s, (2 * K_real - (P.loss ⊤ i : ℝ))) +
        (1 / 2 : ℝ) * (∑ u ∈ ord_range \ P_all.s, routeOrdinaryLoss valid s₀ act u) := by
      have h1 : (∑ i ∈ range p_cut, (2 * K_real - (P.loss ⊤ i : ℝ))) =
          2 * (p_cut : ℝ) * K_real - ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have h2 : (∑ i ∈ P_all.s, (2 * K_real - (P.loss ⊤ i : ℝ))) =
          2 * (P_all.s.card : ℝ) * K_real - ∑ i ∈ P_all.s, (P.loss ⊤ i : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      have h3 := eq_sub_of_add_eq (Finset.sum_sdiff (f := fun i => 2 * K_real - (P.loss ⊤ i : ℝ)) hPall_sub_pcut)
      have h4 : (∑ i ∈ P_all.s, (P.loss ⊤ i : ℝ)) - (∑ i ∈ P_all.s, P_all.c i) = R_ord_avail * K_real ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i hi => hPall_diff_eq i hi]
        dsimp only [R_ord_avail]; field_simp [hK_pos.ne']
      have h5 : R_tot * K_real ^ 2 = R_ord_avail * K_real ^ 2 +
          (1 / 2 : ℝ) * (∑ u ∈ ord_range \ P_all.s, routeOrdinaryLoss valid s₀ act u) := by
        dsimp only [R_tot, R_ord_other]; field_simp [hK_pos.ne']
      linarith only [h1, h2, h3, h4, h5]
    have hord_other_sub : ord_range \ P_all.s ⊆ range p_cut \ P_all.s := fun u hu => by
      rw [mem_sdiff] at hu ⊢; exact ⟨mem_range.2 (by have := mem_range.1 (mem_filter.1 hu.1).1; omega), hu.2⟩
    let term_i : ℕ → ℝ := fun i =>
      (2 * K_real - (P.loss ⊤ i : ℝ)) +
        if i ∈ ord_range \ P_all.s then (1 / 2 : ℝ) * routeOrdinaryLoss valid s₀ act i else 0
    have hsum_term : (∑ i ∈ range p_cut \ P_all.s, (2 * K_real - (P.loss ⊤ i : ℝ))) +
        (1 / 2 : ℝ) * (∑ u ∈ ord_range \ P_all.s, routeOrdinaryLoss valid s₀ act u) =
        ∑ i ∈ range p_cut \ P_all.s, term_i i := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hord_other_sub, ← Finset.mul_sum]
    set S_samp := (Icc 1 sched.g).biUnion (fun p => (Icc 1 (prepLevels sched.d p)).biUnion (posSets p))
    set S_rem := availGates P K_real (sched.b_start (sched.g + 1)) (sched.b_end (sched.g + 1))
    set S_pos_cover := range sched.D ∪ H_hold ∪ S_rem ∪ S_samp
    have hterm_le_zero_outside : ∀ i ∈ range p_cut \ P_all.s, i ∉ S_pos_cover → term_i i ≤ 0 := by
      intro i hi hnot
      rw [mem_sdiff, mem_range] at hi
      have hgeD : sched.D ≤ i := by
        by_contra hlt; exact hnot (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_range.2 (by omega)))))
      have hnot_avail : i ∉ availGates P K_real sched.D p_cut := by
        intro hav
        rw [← (block_available_partition sched).2] at hav
        obtain ⟨p, hp, hpi⟩ := mem_biUnion.1 hav
        by_cases hpg : p = sched.g + 1
        · subst hpg; exact hnot (mem_union_left _ (mem_union_right _ hpi))
        · have hp_le : p ∈ Icc 1 sched.g := mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩
          have hi_lt_end : i < end_pos := by
            have h1 := sched_b_end_le_b_start sched (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) le_rfl
            have h2 := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.1
            unfold availGates at hpi; rw [mem_filter, mem_Ico] at hpi; omega
          cases hact_i : act i with
          | none =>
            have hord : i ∈ ((Icc 1 sched.g).biUnion (fun q => availGates P K_real (sched.b_start q) (sched.b_end q))).filter
                (fun x => act x = none) := mem_filter.2 ⟨mem_biUnion.2 ⟨p, hp_le, hpi⟩, hact_i⟩
            rw [← hunion_ord] at hord
            rcases mem_union.1 hord with hbi | hH
            · exact hi.2 (hPall_s.symm ▸ hbi)
            · exact hnot (mem_union_left _ (mem_union_left _ (mem_union_right _ hH)))
          | some _ =>
            have hsome : (act i).isSome = true := by rw [hact_i]; rfl
            exact hnot (mem_union_right _ ((hact_isSome i hi_lt_end).1 hsome))
      have hloss_gt : 128 * K_real < (P.loss ⊤ i : ℝ) := by
        by_contra hle; push Not at hle
        exact hnot_avail (by unfold availGates; exact mem_filter.2 ⟨mem_Ico.2 ⟨hgeD, hi.1⟩, hle⟩)
      dsimp only [term_i]; split_ifs
      · have hrol_le : routeOrdinaryLoss valid s₀ act i ≤ (P.loss ⊤ i : ℝ) := by
          have hlt : 0 + i < n := by omega
          dsimp only [routeOrdinaryLoss]; simp only [hlt, ↓reduceDIte]
          simpa only [Nat.zero_add] using (Nat.cast_le (α := ℝ)).2 (Nat.sub_le (P.loss ⊤ (0 + i)) _)
        linarith only [hloss_gt, hrol_le, hK_pos]
      · linarith only [hloss_gt, hK_pos]
    have hterm_le_2K : ∀ i, term_i i ≤ 2 * K_real := by
      intro i; dsimp only [term_i]; split_ifs
      · by_cases hlt : 0 + i < n
        · have hrol_le : routeOrdinaryLoss valid s₀ act i ≤ (P.loss ⊤ i : ℝ) := by
            dsimp only [routeOrdinaryLoss]; simp only [hlt, ↓reduceDIte]
            simpa only [Nat.zero_add] using (Nat.cast_le (α := ℝ)).2 (Nat.sub_le (P.loss ⊤ (0 + i)) _)
          linarith only [hrol_le, Nat.cast_nonneg (α := ℝ) (P.loss ⊤ i)]
        · dsimp only [routeOrdinaryLoss]; simp only [hlt, ↓reduceDIte]
          linarith [Nat.cast_nonneg (α := ℝ) (P.loss ⊤ i)]
      · linarith [Nat.cast_nonneg (α := ℝ) (P.loss ⊤ i)]
    have hsamp_term : ∑ i ∈ S_samp, max (term_i i) 0 ≤ J_tot * K_real ^ 2 := by
      have h1 : ∑ i ∈ S_samp, max (term_i i) 0 ≤
          ∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), ∑ u ∈ posSets p j, max (term_i u) 0 :=
        (sum_biUnion_le_of_nonneg _ _ _ (fun _ => le_max_right _ _)).trans
          (Finset.sum_le_sum fun p _ => sum_biUnion_le_of_nonneg _ _ _ (fun _ => le_max_right _ _))
      refine h1.trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro p hp
      have hno_ord : ∀ j ∈ Icc 1 (prepLevels sched.d p), ∀ u ∈ posSets p j, u ∉ ord_range \ P_all.s := by
        intro j hj u hu hmem
        have hW := (hpos_spec p hp j hj).2 u hu
        have hrg := sched.hw_range p hp (j - 1) (by have ⟨hj1, hj2⟩ := mem_Icc.1 hj; omega)
        have hbe_le : sched.b_end (p + 1) ≤ end_pos := by
          by_cases hpeq : p = sched.g
          · subst hpeq; exact le_rfl
          · have h1 := sched_b_end_le_b_start sched (by omega) (show p + 1 < sched.g + 1 by have := (mem_Icc.1 hp).2; omega) le_rfl
            have h2 := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.1; omega
        unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
        have hsome := (hact_isSome u (by omega)).2 (mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨j, hj, hu⟩⟩)
        rw [(mem_filter.1 (mem_sdiff.1 hmem).1).2] at hsome; simp at hsome
      by_cases hdp : isDefPrep p
      · have hJp : (J_good p + J_def p) * K_real ^ 2 =
            2 * (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) * K_real := by
          dsimp only [J_good, J_def]; simp only [hdp, ↓reduceIte, zero_add]; field_simp [hK_pos.ne']
        rw [hJp, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_le_sum; intro j hj
        calc ∑ u ∈ posSets p j, max (term_i u) 0
          _ ≤ ∑ _u ∈ posSets p j, (2 * K_real) := Finset.sum_le_sum fun u _ => max_le (hterm_le_2K u) (by positivity)
          _ = ((posSets p j).card : ℝ) * (2 * K_real) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 2 * (poolSize K_real (sched.L p) j : ℝ) * K_real := by rw [(hpos_spec p hp j hj).1]; ring
      · have hgood := (hdef_dich p hp).resolve_right hdp
        have hJp : (J_good p + J_def p) * K_real ^ 2 =
            ∑ j ∈ Icc 1 (prepLevels sched.d p),
              (poolSize K_real (sched.L p) j : ℝ) *
                (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j * K_real) := by
          dsimp only [J_good, J_def]; simp only [hdp, ↓reduceIte, add_zero, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; field_simp [hK_pos.ne']
        rw [hJp]
        apply Finset.sum_le_sum; intro j hj
        have hθ_nn : 0 ≤ thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j * K_real :=
          mul_nonneg (thetaLevel_pos K_real (sched.L p) _ j (sched_L_pos sched hs_pos p hp)).le hK_pos.le
        calc ∑ u ∈ posSets p j, max (term_i u) 0
          _ ≤ ∑ _u ∈ posSets p j, (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j * K_real) := by
              apply Finset.sum_le_sum; intro u hu
              have hti : term_i u = 2 * K_real - (P.loss ⊤ u : ℝ) := by dsimp only [term_i]; simp [hno_ord j hj u hu]
              rw [hti]; exact max_le (hgood j hj u hu) hθ_nn
          _ = ((posSets p j).card : ℝ) * (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j * K_real) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by rw [(hpos_spec p hp j hj).1]
    have htotal_term : ∑ i ∈ range p_cut \ P_all.s, term_i i ≤ (s_real / 8 + 520 + J_tot) * K_real ^ 2 := by
      have h1 : ∑ i ∈ range p_cut \ P_all.s, term_i i ≤ ∑ i ∈ S_pos_cover, max (term_i i) 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not (range p_cut \ P_all.s) (fun i => i ∈ S_pos_cover)]
        have hneg : ∑ i ∈ (range p_cut \ P_all.s).filter (fun i => i ∉ S_pos_cover), term_i i ≤ 0 :=
          Finset.sum_nonpos fun i hi => hterm_le_zero_outside i (mem_filter.1 hi).1 (mem_filter.1 hi).2
        have hpos : ∑ i ∈ (range p_cut \ P_all.s).filter (fun i => i ∈ S_pos_cover), term_i i ≤
            ∑ i ∈ S_pos_cover, max (term_i i) 0 := by
          rw [Finset.filter_mem_eq_inter]
          exact (Finset.sum_le_sum fun i _ => le_max_left _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => le_max_right _ _))
        linarith only [hneg, hpos]
      have h3 : ∑ i ∈ S_pos_cover, max (term_i i) 0 ≤
          (∑ i ∈ range sched.D, max (term_i i) 0) + (∑ i ∈ H_hold, max (term_i i) 0) +
          (∑ i ∈ S_rem, max (term_i i) 0) + (∑ i ∈ S_samp, max (term_i i) 0) := by
        have hu1 := sum_union_le_of_nonneg (range sched.D ∪ H_hold ∪ S_rem) S_samp (fun i => max (term_i i) 0) (fun _ => le_max_right _ _)
        have hu2 := sum_union_le_of_nonneg (range sched.D ∪ H_hold) S_rem (fun i => max (term_i i) 0) (fun _ => le_max_right _ _)
        have hu3 := sum_union_le_of_nonneg (range sched.D) H_hold (fun i => max (term_i i) 0) (fun _ => le_max_right _ _)
        linarith only [hu1, hu2, hu3]
      have hD_sum : ∑ i ∈ range sched.D, max (term_i i) 0 ≤ 260 * K_real ^ 2 := by
        have hle : ∑ i ∈ range sched.D, max (term_i i) 0 ≤ (sched.D : ℝ) * (2 * K_real) := by
          calc _ ≤ ∑ _i ∈ range sched.D, (2 * K_real) := Finset.sum_le_sum fun i _ => max_le (hterm_le_2K i) (by positivity)
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        nlinarith only [hle, hD_le, hK_ge1]
      have hH_sum : ∑ i ∈ H_hold, max (term_i i) 0 ≤ 260 * K_real ^ 2 := by
        have hle : ∑ i ∈ H_hold, max (term_i i) 0 ≤ (H_hold.card : ℝ) * (2 * K_real) := by
          calc _ ≤ ∑ _i ∈ H_hold, (2 * K_real) := Finset.sum_le_sum fun i _ => max_le (hterm_le_2K i) (by positivity)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hH_r : (H_hold.card : ℝ) ≤ (sched.D : ℝ) := by exact_mod_cast hH_card.le
        nlinarith only [hle, hH_r, hD_le, hK_ge1]
      have hrem_sum : ∑ i ∈ S_rem, max (term_i i) 0 ≤ (s_real / 8) * K_real ^ 2 := by
        have hle : ∑ i ∈ S_rem, max (term_i i) 0 ≤ (S_rem.card : ℝ) * (2 * K_real) := by
          calc _ ≤ ∑ _i ∈ S_rem, (2 * K_real) := Finset.sum_le_sum fun i _ => max_le (hterm_le_2K i) (by positivity)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (S_rem.card : ℝ) = (sched.rem_size : ℝ) := by exact_mod_cast sched.hb_rem_card
        have hrub : (sched.rem_size : ℝ) ≤ s_real * K_real / 16 := sched.hrem_ub
        nlinarith only [hle, hcard, hrub, hK_pos]
      linarith only [h1, h3, hD_sum, hH_sum, hrem_sum, hsamp_term]
    have h2n_le_1 : 2 * (P_all.s.card : ℝ) / K_real ^ 2 ≤ 1 := by
      have h1 : (P_all.s.card : ℝ) ≤ t * K_real := by
        have htk : t * K_real = (n : ℝ) := mul_div_cancel₀ _ ht_pos.ne'
        linarith only [(Nat.cast_le (α := ℝ)).2 hcard_le_n, htk]
      rw [div_le_one (by positivity)]
      nlinarith only [h1, h2t_K, hK_pos]
    have hsum_plus2 : (∑ i ∈ P_all.s, (P_all.c i + 2)) / K_real ^ 2 =
        (∑ i ∈ P_all.s, P_all.c i) / K_real ^ 2 + 2 * (P_all.s.card : ℝ) / K_real ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div]; ring
    have hdiv_step : (2 * (p_cut : ℝ) * K_real - ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ)) / K_real ^ 2 -
        (2 * (P_all.s.card : ℝ) / K_real - (∑ i ∈ P_all.s, P_all.c i) / K_real ^ 2) + R_tot ≤
        s_real / 8 + 520 + J_tot := by
      have hlhs : ((2 * (p_cut : ℝ) * K_real - ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ)) -
          (2 * (P_all.s.card : ℝ) * K_real - ∑ i ∈ P_all.s, P_all.c i) + R_tot * K_real ^ 2) / K_real ^ 2 =
          (2 * (p_cut : ℝ) * K_real - ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ)) / K_real ^ 2 -
          (2 * (P_all.s.card : ℝ) / K_real - (∑ i ∈ P_all.s, P_all.c i) / K_real ^ 2) + R_tot := by
        field_simp [hK_pos.ne']
      rw [← hlhs, hdiff_id, hsum_term]
      exact (div_le_iff₀ (by positivity)).2 htotal_term
    rw [hsum_plus2]
    linarith only [hbase_cut, hdiv_step, h2n_le_1, hs_pos]
  -- 6. Self-payment for every S_idx ⊆ P_all.s
  have hself_pay : ∀ (S_idx : Finset ℕ) (hS : S_idx ⊆ P_all.s),
      let P_I := CostWindows.part P_all hS
      let b := ((P_all.s.card : ℝ) - (S_idx.card : ℝ)) / K_real
      let Q := CostWindows.amount P_I P_I.s (CostWindows.cover P_I P_I.s) K_real / K_real ^ 2
      J_tot + 600 ≤ s_real + R_tot / 2 + Q + 6 * b := by
    intro S_idx hS P_I b Q
    have hb_nn : 0 ≤ b := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (Finset.card_le_card hS))) hK_pos.le
    have hQ_nn : 0 ≤ Q := by
      dsimp only [Q]
      apply div_nonneg _ (by positivity)
      exact le_trans (Nat.cast_nonneg _) ((CostWindows.cover_support P_I P_I.s).nonneg le_rfl K_real)
    by_cases hZ_small : Z ≤ 5 * s_real
    · have hs_big : (32 * absCJ + 20000) ^ (20 : ℕ) ≤ s_real :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hs_lo)
      have h32_nn : 0 ≤ 32 * absCJ + 20000 := by linarith only [absCJ_nonneg]
      have hs_1_20 : 32 * absCJ + 20000 ≤ s_real ^ (1 / 20 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hs_big (by norm_num : (0 : ℝ) ≤ 1 / 20)
        rw [← Real.rpow_natCast, ← Real.rpow_mul h32_nn,
            show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      have h5_1_20 : (5 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
        have h1 := Real.rpow_le_rpow (by norm_num) (show (5 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 20)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      have hZ_1_20 : Z ^ (1 / 20 : ℝ) ≤ 2 * s_real ^ (1 / 20 : ℝ) := by
        calc Z ^ (1 / 20 : ℝ)
          _ ≤ (5 * s_real) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by linarith only [hZ_ge1]) hZ_small (by norm_num)
          _ = (5 : ℝ) ^ (1 / 20 : ℝ) * s_real ^ (1 / 20 : ℝ) := Real.mul_rpow (by norm_num) hs_pos.le
          _ ≤ 2 * s_real ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right h5_1_20 (by positivity)
      have hs_ge1 : (1 : ℝ) ≤ s_real := le_trans (one_le_pow₀ (by norm_num)) hs_410
      have hs_1_20_ge1 : (1 : ℝ) ≤ s_real ^ (1 / 20 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
      have hs_prod : s_real ^ (1 / 20 : ℝ) * s_real ^ (19 / 20 : ℝ) = s_real := by
        rw [← Real.rpow_add hs_pos]; norm_num
      have h2 : absCJ * (1 + 2 * s_real ^ (1 / 20 : ℝ)) + 600 ≤ (3 * absCJ + 600) * s_real ^ (1 / 20 : ℝ) := by
        nlinarith only [absCJ_nonneg, hs_1_20_ge1]
      have h3 : 3 * absCJ + 600 ≤ s_real ^ (19 / 20 : ℝ) := by
        have : s_real ^ (1 / 20 : ℝ) ≤ s_real ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
        linarith only [hs_1_20, this, absCJ_nonneg]
      have h4 : (3 * absCJ + 600) * s_real ^ (1 / 20 : ℝ) ≤ s_real := by
        calc (3 * absCJ + 600) * s_real ^ (1 / 20 : ℝ)
          _ ≤ s_real ^ (19 / 20 : ℝ) * s_real ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hs_pos.le _)
          _ = s_real := by rw [mul_comm, hs_prod]
      have h5 : absCJ * (1 + Z ^ (1 / 20 : ℝ)) ≤ absCJ * (1 + 2 * s_real ^ (1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hZ_1_20]) absCJ_nonneg
      linarith only [hJ_tot_le, h5, h2, h4, hR_tot_nn, hQ_nn, hb_nn]
    · push Not at hZ_small
      have hne : defPrepsLT.Nonempty := by
        by_contra hempty
        have : Z = 5 * s_real := by dsimp only [Z]; simp [hempty]
        linarith only [this, hZ_small]
      obtain ⟨p_star, hp_star_mem, hZ_eq_L⟩ := Finset.exists_mem_eq_sup' hne sched.L
      have hZ_eq : Z = sched.L p_star := by
        have hmax : max (5 * s_real) (defPrepsLT.sup' hne sched.L) = defPrepsLT.sup' hne sched.L := by
          apply max_eq_right
          by_contra hlt; push Not at hlt
          have : Z = 5 * s_real := by dsimp only [Z]; simp only [hne, ↓reduceDIte]; exact max_eq_left hlt.le
          linarith only [this, hZ_small]
        dsimp only [Z]; simp only [hne, ↓reduceDIte, hmax]; exact hZ_eq_L
      have hp_star_rg := (mem_filter.1 hp_star_mem).1
      have hp_star_Icc : p_star ∈ Icc 1 sched.g := mem_Icc.2 ⟨(mem_Icc.1 hp_star_rg).1, by have := (mem_Icc.1 hp_star_rg).2; omega⟩
      have hp_star_lt_g : p_star < sched.g := by have := (mem_Icc.1 hp_star_rg).2; have := sched.hg_ge; omega
      obtain ⟨j0, hj0_lt, hdef_W⟩ := (mem_filter.1 hp_star_mem).2
      set i_start := sched.w_start p_star j0
      set i_end := sched.w_end p_star j0
      set W := availGates P K_real i_start i_end
      set θ := thetaLevel K_real (sched.L p_star) (canonWold K_real sched.L sched.d p_star (j0 + 1)) (j0 + 1)
      have hw_rg := sched.hw_range p_star hp_star_Icc j0 hj0_lt
      have hb_next_rg := sched.hb_range (p_star + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      obtain ⟨m_start, hlower⟩ := hbarrier_part S_idx hS i_start (by omega) (by omega)
      obtain ⟨m_end, hupper⟩ := hbarrier_part S_idx hS i_end (by omega) (by omega)
      have hW_sub : CostWindows.window P_I.s i_start i_end ⊆ W := fun u hu => by
        unfold CostWindows.window at hu; rw [mem_filter] at hu
        have hu_av := (hPall_ord u (hS hu.1)).1
        unfold availGates at hu_av; rw [mem_filter] at hu_av
        exact mem_filter.2 ⟨mem_Ico.2 hu.2, hu_av.2⟩
      have hW_omit_sub : W \ CostWindows.window P_I.s i_start i_end ⊆
          posSets p_star (j0 + 1) ∪ H_hold ∪ (P_all.s \ S_idx) := by
        intro u hu
        rw [mem_sdiff] at hu
        have hu_W := hu.1; unfold W availGates at hu_W; rw [mem_filter, mem_Ico] at hu_W
        have hu_blk : u ∈ availGates P K_real (sched.b_start (p_star + 1)) (sched.b_end (p_star + 1)) :=
          mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hu_W.2⟩
        have hu_lt_end : u < end_pos := by
          have h1 := sched_b_end_le_b_start sched (by omega) (show p_star + 1 < sched.g + 1 by omega) le_rfl
          have h2 := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.1; omega
        cases hact_u : act u with
        | none =>
          have hu_ord : u ∈ ((Icc 1 sched.g).biUnion (fun q => availGates P K_real (sched.b_start q) (sched.b_end q))).filter
              (fun x => act x = none) :=
            mem_filter.2 ⟨mem_biUnion.2 ⟨p_star + 1, mem_Icc.2 ⟨by omega, by omega⟩, hu_blk⟩, hact_u⟩
          rw [← hunion_ord] at hu_ord
          rcases mem_union.1 hu_ord with hbi | hH
          · exact mem_union_right _ (mem_sdiff.2 ⟨hPall_s.symm ▸ hbi, fun huS => hu.2 (mem_filter.2 ⟨huS, hu_W.1⟩)⟩)
          · exact mem_union_left _ (mem_union_right _ hH)
        | some _ =>
          have hsome : (act u).isSome = true := by rw [hact_u]; rfl
          obtain ⟨p', hp', hmem_j⟩ := mem_biUnion.1 ((hact_isSome u hu_lt_end).1 hsome)
          obtain ⟨j', hj', hu_pos⟩ := mem_biUnion.1 hmem_j
          have hW' := (hpos_spec p' hp' j' hj').2 u hu_pos
          have hw_rg' := sched.hw_range p' hp' (j' - 1) (by have ⟨h1, h2⟩ := mem_Icc.1 hj'; omega)
          unfold availGates at hW'; rw [mem_filter, mem_Ico] at hW'
          have hp'_eq : p' = p_star := by
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · have := sched_b_end_le_b_start sched (by omega) (show p' + 1 < p_star + 1 by omega) (by omega); omega
            · have := sched_b_end_le_b_start sched (by omega) (show p_star + 1 < p' + 1 by omega) (by have := (mem_Icc.1 hp').2; omega); omega
          subst p'
          have hj'_eq : j' = j0 + 1 := by
            have hmono_w : ∀ a b, a < b → b < prepLevels sched.d p_star →
                sched.warm_end p_star a ≤ sched.w_start p_star b := by
              intro a b hab hb
              induction b with
              | zero => omega
              | succ k ih =>
                by_cases hak : a = k
                · subst hak; exact sched.hw_mono p_star hp_star_Icc a hb
                · have h1 := ih (by omega) (by omega)
                  have h2 := sched.hw_range p_star hp_star_Icc k (by omega)
                  have h3 := sched.hw_mono p_star hp_star_Icc k hb
                  omega
            have ⟨hj'1, hj'2⟩ := mem_Icc.1 hj'
            by_contra hne'
            rcases lt_or_gt_of_ne (show j' - 1 ≠ j0 by omega) with hlt | hgt
            · have := hmono_w (j' - 1) j0 hlt hj0_lt
              have hr := sched.hw_range p_star hp_star_Icc (j' - 1) (by omega); omega
            · have := hmono_w j0 (j' - 1) hgt (by omega)
              have hr := sched.hw_range p_star hp_star_Icc j0 hj0_lt; omega
          subst hj'_eq
          exact mem_union_left _ (mem_union_left _ hu_pos)
      have hW_omit : ((W \ CostWindows.window P_I.s i_start i_end).card : ℝ) ≤
          132 * K_real * (b + s_real + Z ^ (1 / 20 : ℝ) + 1) := by
        have hc1 : (W \ CostWindows.window P_I.s i_start i_end).card ≤
            (posSets p_star (j0 + 1)).card + H_hold.card + (P_all.s \ S_idx).card := by
          calc _ ≤ (posSets p_star (j0 + 1) ∪ H_hold ∪ (P_all.s \ S_idx)).card := Finset.card_le_card hW_omit_sub
            _ ≤ (posSets p_star (j0 + 1) ∪ H_hold).card + (P_all.s \ S_idx).card := Finset.card_union_le _ _
            _ ≤ _ := by linarith [Finset.card_union_le (posSets p_star (j0 + 1)) H_hold]
        have hc_pos : ((posSets p_star (j0 + 1)).card : ℝ) ≤ 2 * K_real * Z ^ (1 / 20 : ℝ) := by
          rw [(hpos_spec p_star hp_star_Icc (j0 + 1) (mem_Icc.2 ⟨by omega, by omega⟩)).1]
          have h1 := poolSize_le_base K_real Z (j0 + 1) hK_ge1 hZ_ge1 (by omega)
          have h2 : Z ^ (1 / 32 : ℝ) ≤ Z ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
          rw [← hZ_eq]; nlinarith only [h1, h2, hK_pos]
        have hc_H : (H_hold.card : ℝ) ≤ 130 * K_real := by
          have h1 : (H_hold.card : ℝ) ≤ (sched.D : ℝ) := by exact_mod_cast hH_card.le
          nlinarith only [h1, hD_le, hK_ge1]
        have hc_b : ((P_all.s \ S_idx).card : ℝ) = b * K_real := by
          rw [Finset.card_sdiff_of_subset hS, Nat.cast_sub (Finset.card_le_card hS)]
          dsimp only [b]; field_simp [hK_pos.ne']
        have hc1_r : ((W \ CostWindows.window P_I.s i_start i_end).card : ℝ) ≤
            ((posSets p_star (j0 + 1)).card : ℝ) + (H_hold.card : ℝ) + ((P_all.s \ S_idx).card : ℝ) := by exact_mod_cast hc1
        nlinarith only [hc1_r, hc_pos, hc_H, hc_b, hK_pos, hs_pos, hb_nn, Real.rpow_nonneg (by linarith only [hZ_ge1]) (1 / 20 : ℝ)]
      have hZ_100 : (2 : ℝ) ^ (100 : ℕ) ≤ Z := hZ_eq.symm ▸ sched_L_ge_pow100 sched hs_pos p_star hp_star_Icc
      have hW_size : Z * K_real / (1152 * (logTwo Z) ^ 2) ≤ (W.card : ℝ) := by
        rw [sched.hw_card p_star hp_star_Icc j0 hj0_lt]
        unfold targetWinSize; rw [← hZ_eq]
        have hfl : Z * K_real / (64 * ((j0 + 1 : ℕ) : ℝ) ^ 2) - 1 ≤ (⌊Z * K_real / (64 * ((j0 + 1 : ℕ) : ℝ) ^ 2)⌋₊ : ℝ) := by
          linarith [Nat.lt_floor_add_one (Z * K_real / (64 * ((j0 + 1 : ℕ) : ℝ) ^ 2))]
        have ⟨_, _, _, hdp_ub⟩ := canonD_specs Z hZ_100
        rw [hZ_eq, ← sched.hd_eq p_star hp_star_Icc] at hdp_ub
        have hlogZ_100 : (100 : ℝ) ≤ logTwo Z := by
          have h1 := Real.log_le_log (by positivity) hZ_100; rw [Real.log_pow] at h1
          exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
        have hj0_ub : ((j0 + 1 : ℕ) : ℝ) ≤ 4 * logTwo Z := by
          have : (j0 + 1 : ℕ) ≤ sched.d p_star + 1 := by unfold prepLevels at hj0_lt; split_ifs at hj0_lt <;> omega
          have h2 : ((j0 + 1 : ℕ) : ℝ) ≤ (sched.d p_star : ℝ) + 1 := by exact_mod_cast this
          rw [← hZ_eq] at hdp_ub; unfold logTwo at hlogZ_100 ⊢; linarith only [h2, hdp_ub, hlogZ_100]
        have hden : 64 * ((j0 + 1 : ℕ) : ℝ) ^ 2 ≤ 1024 * (logTwo Z) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hj0_ub 2; linarith only [this]
        have hdiv : Z * K_real / (1024 * (logTwo Z) ^ 2) ≤ Z * K_real / (64 * ((j0 + 1 : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hgap : 1 ≤ Z * K_real / (1024 * (logTwo Z) ^ 2) - Z * K_real / (1152 * (logTwo Z) ^ 2) := by
          have hdiff : Z * K_real / (1024 * (logTwo Z) ^ 2) - Z * K_real / (1152 * (logTwo Z) ^ 2) =
              Z * K_real / (9216 * (logTwo Z) ^ 2) := by ring
          rw [hdiff, one_le_div (by positivity)]
          have hlogZ_le : logTwo Z ≤ 16 * Z ^ (1 / 4 : ℝ) := by
            have ha := logTwo_le_rpow Z (1 / 4) (by linarith only [hZ_ge1]) (by norm_num)
            have ⟨hl1, _⟩ := log2_bounds
            have hb : (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Real.log 2 := by linarith only [hl1]
            exact ha.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith only [hb, Real.rpow_pos_of_pos (by linarith only [hZ_ge1]) (1 / 4 : ℝ)]))
          have hsq : (logTwo Z) ^ 2 ≤ 256 * Z ^ (1 / 2 : ℝ) := by
            have h1 := pow_le_pow_left₀ (by linarith only [hlogZ_100]) hlogZ_le 2
            have h2 : (Z ^ (1 / 4 : ℝ)) ^ 2 = Z ^ (1 / 2 : ℝ) := by rw [sq, ← Real.rpow_add (by linarith only [hZ_ge1])]; norm_num
            nlinarith only [h1, h2]
          have hZ_half : (9216 * 256 : ℝ) ≤ Z ^ (1 / 2 : ℝ) := by
            have ha := Real.rpow_le_rpow (by positivity) hZ_100 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                show ((100 : ℕ) : ℝ) * (1 / 2) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ha
            exact le_trans (by norm_num) ha
          have hsqZ : Z ^ (1 / 2 : ℝ) * Z ^ (1 / 2 : ℝ) = Z := by rw [← Real.rpow_add (by linarith only [hZ_ge1])]; norm_num
          nlinarith only [hsq, hZ_half, hsqZ, hK_ge1, Real.rpow_pos_of_pos (by linarith only [hZ_ge1]) (1 / 2 : ℝ)]
        linarith only [hfl, hdiv, hgap]
      have hZ_400 : (2 : ℝ) ^ (400 : ℕ) ≤ Z := by
        have h1 : (2 : ℝ) ^ (400 : ℕ) ≤ s_real := (two_pow_mono_real (by omega)).trans hs_410
        exact h1.trans (le_trans (by linarith only [hs_pos]) hZ_ge_5s)
      have hZ_C : (32 * (132 : ℝ) + 1000) ^ (20 : ℕ) ≤ Z := by
        have h1 : (32 * (132 : ℝ) + 1000) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (400 : ℕ) :=
          calc (32 * (132 : ℝ) + 1000) ^ (20 : ℕ)
            _ ≤ ((2 : ℝ) ^ (13 : ℕ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) 20
            _ = (2 : ℝ) ^ (260 : ℕ) := by rw [← pow_mul]
            _ ≤ (2 : ℝ) ^ (400 : ℕ) := two_pow_mono_real (by omega)
        exact h1.trans hZ_400
      have hθ_lb : Z ^ (-1 / 12 : ℝ) ≤ θ := by rw [hZ_eq]; exact le_max_left _ _
      have hθ_ub : θ ≤ 2 := by
        have hL_pos_s : 0 < sched.L p_star := sched_L_pos sched hs_pos p_star hp_star_Icc
        have hL_log_s : (2 : ℝ) ^ (22 : ℕ) ≤ logTwo (sched.L p_star) := by
          have hC : (2 : ℝ) ^ (90 : ℕ) ≤ 256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ) := by
            linarith [abs_nonneg (absCExp 102400 386)]
          have hs_pow : (2 : ℝ) ^ (⌈256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ)⌉₊) ≤ s_real :=
            (le_max_right _ _).trans ((le_max_right _ _).trans hs_lo)
          have h22_le : (2 ^ 22 : ℕ) ≤ ⌈256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ)⌉₊ := by
            have : ((2 ^ 22 : ℕ) : ℝ) ≤ 256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ) :=
              (by norm_num : ((2 ^ 22 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (90 : ℕ)).trans hC
            exact_mod_cast this.trans (Nat.le_ceil _)
          have hLp_pow : (2 : ℝ) ^ (2 ^ 22 : ℕ) ≤ sched.L p_star :=
            (two_pow_mono_real h22_le).trans (hs_pow.trans (by linarith only [hZ_ge_5s, hZ_eq, hs_pos]))
          have hl := Real.log_le_log (by positivity) hLp_pow; rw [Real.log_pow] at hl
          have : ((2 ^ 22 : ℕ) : ℝ) ≤ logTwo (sched.L p_star) := (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using hl)
          rw [Nat.cast_pow, Nat.cast_ofNat] at this; exact this
        have hW_cond : K_real * (sched.L p_star) ^ (1 / (32 * Real.sqrt ((j0 + 1 : ℕ) : ℝ))) ≤
            canonWold K_real sched.L sched.d p_star (j0 + 1) ∨
            (K_real ≤ canonWold K_real sched.L sched.d p_star (j0 + 1) ∧ sched.L p_star ≤ (2 : ℝ) ^ (j0 + 1)) := by
          unfold canonWold; split_ifs with hc1 hc2 hc3 hc4
          · left
            have h1 : (sched.L p_star) ^ (1 / (32 * Real.sqrt ((j0 + 1 : ℕ) : ℝ))) ≤ (sched.L p_star) ^ (1 / 32 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hZ_ge1, hZ_eq])
              have : (1 : ℝ) ≤ Real.sqrt ((j0 + 1 : ℕ) : ℝ) := by
                rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_cast; omega
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have h2 : 2 * (sched.L p_star) ^ (1 / 32 : ℝ) ≤ sched.L p_star := by
              have ha := Real.rpow_le_rpow (by positivity) (hZ_eq ▸ hZ_100) (by norm_num : (0 : ℝ) ≤ 31 / 32)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at ha
              have hb : (2 : ℝ) ≤ (sched.L p_star) ^ (31 / 32 : ℝ) := by
                calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                  _ ≤ (2 : ℝ) ^ (((100 : ℕ) : ℝ) * (31 / 32 : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ ≤ (sched.L p_star) ^ (31 / 32 : ℝ) := ha
              have hc : (sched.L p_star) ^ (1 / 32 : ℝ) * (sched.L p_star) ^ (31 / 32 : ℝ) = sched.L p_star := by
                rw [← Real.rpow_add hL_pos_s]; norm_num
              nlinarith only [hb, hc, Real.rpow_pos_of_pos hL_pos_s (1 / 32 : ℝ)]
            nlinarith only [h1, h2, hK_pos]
          · left
            have h1 := poolSize_ge K_real (sched.L p_star) (j0 + 1 - 1)
            have h2 : (sched.L p_star) ^ (1 / (32 * Real.sqrt ((j0 + 1 : ℕ) : ℝ))) ≤
                (sched.L p_star) ^ (1 / (32 * Real.sqrt ((j0 + 1 - 1 : ℕ) : ℝ))) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hZ_ge1, hZ_eq])
              have hpos_j0 : 0 < ((j0 + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j0 + 1 - 1)
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              have : Real.sqrt ((j0 + 1 - 1 : ℕ) : ℝ) ≤ Real.sqrt ((j0 + 1 : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by norm_cast; omega)
              linarith
            exact (mul_le_mul_of_nonneg_left h2 hK_pos.le).trans h1
          · right
            refine ⟨?_, ?_⟩
            · have h1 := poolSize_ge K_real (sched.L 1) (sched.d 1)
              have h2 : (1 : ℝ) ≤ (sched.L 1) ^ (1 / (32 * Real.sqrt (sched.d 1 : ℝ))) :=
                Real.one_le_rpow (le_trans (by norm_num) (sched_L_ge_pow100 sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩))) (by positivity)
              nlinarith only [h1, h2, hK_pos]
            · have ⟨_, hdp_lb, _, _⟩ := canonD_specs (sched.L p_star) (sched_L_ge_pow100 sched hs_pos p_star hp_star_Icc)
              rw [← sched.hd_eq p_star hp_star_Icc] at hdp_lb
              have h2d : sched.L p_star ≤ (2 : ℝ) ^ (sched.d p_star) := by
                have hlog1 : (1 : ℝ) ≤ logTwo (sched.L p_star) := by linarith only [hL_log_s, show (1 : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) by norm_num]
                have h1 : (2 : ℝ) ^ (16 : ℕ) * sched.L p_star ≤ ((2 ^ 16 * 2 ^ sched.d p_star : ℕ) : ℝ) := by
                  nlinarith only [hdp_lb, hlog1, hL_pos_s, show (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (71 : ℕ) by norm_num]
                push_cast at h1; linarith only [h1]
              exact h2d.trans (two_pow_mono_real (by omega))
          · right
            refine ⟨le_min ?_ ?_, ?_⟩
            · have h1 := poolSize_ge K_real (sched.L p_star) (sched.d p_star)
              have h2 : (1 : ℝ) ≤ (sched.L p_star) ^ (1 / (32 * Real.sqrt (sched.d p_star : ℝ))) :=
                Real.one_le_rpow (by linarith only [hZ_ge1, hZ_eq]) (by positivity)
              nlinarith only [h1, h2, hK_pos]
            · rw [hc4]
              have h1 := poolSize_ge K_real (sched.L 1) (sched.d 1)
              have h2 : (1 : ℝ) ≤ (sched.L 1) ^ (1 / (32 * Real.sqrt (sched.d 1 : ℝ))) :=
                Real.one_le_rpow (le_trans (by norm_num) (sched_L_ge_pow100 sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩))) (by positivity)
              nlinarith only [h1, h2, hK_pos]
            · have ⟨_, hdp_lb, _, _⟩ := canonD_specs (sched.L p_star) (sched_L_ge_pow100 sched hs_pos p_star hp_star_Icc)
              rw [← sched.hd_eq p_star hp_star_Icc] at hdp_lb
              have h2d : sched.L p_star ≤ (2 : ℝ) ^ (sched.d p_star) := by
                have hlog1 : (1 : ℝ) ≤ logTwo (sched.L p_star) := by linarith only [hL_log_s, show (1 : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) by norm_num]
                have h1 : (2 : ℝ) ^ (16 : ℕ) * sched.L p_star ≤ ((2 ^ 16 * 2 ^ sched.d p_star : ℕ) : ℝ) := by
                  nlinarith only [hdp_lb, hlog1, hL_pos_s, show (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (71 : ℕ) by norm_num]
                push_cast at h1; linarith only [h1]
              exact h2d.trans (two_pow_mono_real (by omega))
          · right
            refine ⟨le_min ?_ ?_, ?_⟩
            · have h1 := poolSize_ge K_real (sched.L p_star) (sched.d p_star)
              have h2 : (1 : ℝ) ≤ (sched.L p_star) ^ (1 / (32 * Real.sqrt (sched.d p_star : ℝ))) :=
                Real.one_le_rpow (by linarith only [hZ_ge1, hZ_eq]) (by positivity)
              nlinarith only [h1, h2, hK_pos]
            · have hp1 : p_star - 1 ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, by omega⟩
              have h1 := poolSize_ge K_real (sched.L (p_star - 1)) (sched.d (p_star - 1) + 1)
              have h2 : (1 : ℝ) ≤ (sched.L (p_star - 1)) ^ (1 / (32 * Real.sqrt ((sched.d (p_star - 1) + 1 : ℕ) : ℝ))) :=
                Real.one_le_rpow (le_trans (by norm_num) (sched_L_ge_pow100 sched hs_pos (p_star - 1) hp1)) (by positivity)
              nlinarith only [h1, h2, hK_pos]
            · have ⟨_, hdp_lb, _, _⟩ := canonD_specs (sched.L p_star) (sched_L_ge_pow100 sched hs_pos p_star hp_star_Icc)
              rw [← sched.hd_eq p_star hp_star_Icc] at hdp_lb
              have h2d : sched.L p_star ≤ (2 : ℝ) ^ (sched.d p_star) := by
                have hlog1 : (1 : ℝ) ≤ logTwo (sched.L p_star) := by linarith only [hL_log_s, show (1 : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) by norm_num]
                have h1 : (2 : ℝ) ^ (16 : ℕ) * sched.L p_star ≤ ((2 ^ 16 * 2 ^ sched.d p_star : ℕ) : ℝ) := by
                  nlinarith only [hdp_lb, hlog1, hL_pos_s, show (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (71 : ℕ) by norm_num]
                push_cast at h1; linarith only [h1]
              exact h2d.trans (two_pow_mono_real (by omega))
        have h1 := thetaLevel_le_one K_real (sched.L p_star) (canonWold K_real sched.L sched.d p_star (j0 + 1)) (j0 + 1)
          hK_pos hL_pos_s hL_log_s (by omega) hW_cond
        linarith only [h1]
      have hsurcharge_I : CostWindows.surcharge P_I (fun k => (P.loss ⊤ k : ℝ)) ≤ R_tot * K_real ^ 2 := by
        unfold CostWindows.surcharge
        have h1 : ∑ k ∈ P_I.s, ((P.loss ⊤ k : ℝ) - P_I.c k) = ∑ k ∈ S_idx, routeOrdinaryLoss valid s₀ act k :=
          Finset.sum_congr rfl fun k hk => hPall_diff_eq k (hS hk)
        have h2 : ∑ k ∈ S_idx, routeOrdinaryLoss valid s₀ act k ≤ ∑ k ∈ P_all.s, routeOrdinaryLoss valid s₀ act k :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun u _ _ => routeOrdinaryLoss_nonneg valid s₀ act u)
        have h3 : (∑ k ∈ P_all.s, routeOrdinaryLoss valid s₀ act k) = R_ord_avail * K_real ^ 2 := by
          dsimp only [R_ord_avail]; field_simp [hK_pos.ne']
        have h4 : R_ord_avail * K_real ^ 2 ≤ R_tot * K_real ^ 2 :=
          mul_le_mul_of_nonneg_right (by dsimp only [R_tot]; linarith only [hR_other_nn]) (by positivity)
        linarith only [h1, h2, h3, h4]
      have hself := deficient_window_self_payment P P_I i_start i_end m_start m_end sched.D W
        K_real θ Z s_real R_tot Q b 132 hK_ge1 hD_le (by norm_num) ⟨hZ_400, hZ_C⟩ hθ_lb hθ_ub
        hs_pos.le hR_tot_nn hQ_nn hb_nn hW_size hW_sub hW_omit hlower hupper
        (fun k hk => hPall_c_le k (hS hk))
        (by dsimp only [Q]; field_simp [hK_pos.ne']; exact le_rfl)
        hsurcharge_I hdef_W
      have hJ_half_Z : J_tot + 600 ≤ (1 / 2 : ℝ) * Z ^ (3 / 10 : ℝ) := by
        have hZ_big : (32 * absCJ + 20000) ^ (20 : ℕ) ≤ Z :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans hs_lo)).trans (by linarith only [hZ_ge_5s, hs_pos])
        have h32_nn : 0 ≤ 32 * absCJ + 20000 := by linarith only [absCJ_nonneg]
        have hZ_1_20 : 32 * absCJ + 20000 ≤ Z ^ (1 / 20 : ℝ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hZ_big (by norm_num : (0 : ℝ) ≤ 1 / 20)
          rw [← Real.rpow_natCast, ← Real.rpow_mul h32_nn,
              show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one] at h1
          exact h1
        have hZ_1_4 : Z ^ (1 / 20 : ℝ) ≤ Z ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
        have hZ_prod : Z ^ (1 / 20 : ℝ) * Z ^ (1 / 4 : ℝ) = Z ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_add (by linarith only [hZ_ge1])]; norm_num
        have hZ1 : (1 : ℝ) ≤ Z ^ (1 / 20 : ℝ) := Real.one_le_rpow hZ_ge1 (by norm_num)
        have h1 : absCJ * (1 + Z ^ (1 / 20 : ℝ)) + 600 ≤ (2 * absCJ + 600) * Z ^ (1 / 20 : ℝ) := by
          nlinarith only [absCJ_nonneg, hZ1]
        have h2 : 2 * (2 * absCJ + 600) ≤ Z ^ (1 / 4 : ℝ) := by linarith only [hZ_1_20, hZ_1_4, absCJ_nonneg]
        have h3 : (2 * absCJ + 600) * Z ^ (1 / 20 : ℝ) ≤ (1 / 2 : ℝ) * Z ^ (3 / 10 : ℝ) := by
          rw [← hZ_prod]
          have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ Z ^ (1 / 20 : ℝ))
          linarith only [this]
        linarith only [hJ_tot_le, h1, h3]
      linarith only [hself, hJ_half_Z, hs_pos, hR_tot_nn, hQ_nn, hb_nn]
  -- 7. Apply target_ge_or_clipped
  have hP_ne : P_all.s.Nonempty := by
    have h1 := (hG_spec 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).2.2.2.2.1
    rw [(hG_spec 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).2.1] at h1
    obtain ⟨u, hu⟩ := Finset.card_pos.1 h1
    exact ⟨u, hPall_s.symm ▸ mem_biUnion.2 ⟨1, mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩, hu⟩⟩
  have htarget := target_ge_or_clipped P_all n t K_real v s_real R_tot J_tot 600
    hK_pos ht_pos rfl hcard_le_n hP_ne heq5 hself_pay
  rw [hPall_img] at htarget
  -- 8. Prove n / 2 ≤ |(sourceUnionOne g G)|
  have hP_card_ge : (n : ℝ) / 2 ≤ ((sourceUnionOne sched.g G).card : ℝ) := by
    rw [← hPall_img, Finset.card_image_of_injOn P_all.separate]
    have htk : t * K_real = (n : ℝ) := mul_div_cancel₀ _ ht_pos.ne'
    have hav_ge : (3 : ℝ) * (n : ℝ) / 4 ≤ ((availGates P K_real sched.D p_cut).card : ℝ) := by
      have hbad_le : ((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card * (128 * K_real) ≤
          ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ) := by
        set B := (Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)
        calc (B.card : ℝ) * (128 * K_real)
          _ = ∑ _i ∈ B, (128 * K_real) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ B, (P.loss ⊤ i : ℝ) := Finset.sum_le_sum fun i hi => le_of_lt (not_le.1 (mem_filter.1 hi).2)
          _ ≤ ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 (mem_filter.1 hi).1).2) (fun _ _ _ => Nat.cast_nonneg _)
      have hloss_le_t : (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) ≤ t * K_real ^ 2 :=
        (div_le_iff₀ (by positivity)).1 (by linarith only [hloss_cut, hv_nn, hs_pos])
      have hbad_r : (((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card : ℝ) ≤ (n : ℝ) / 128 := by
        have h1 : (((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card : ℝ) * (128 * K_real) ≤
            (n : ℝ) * K_real := by
          have htk2 : t * K_real ^ 2 = (n : ℝ) * K_real := by rw [sq, ← mul_assoc, htk]
          linarith only [hbad_le, hloss_le_t, htk2]
        nlinarith only [h1, hK_pos]
      have hD_le_pcut : sched.D ≤ p_cut := by
        have h1 := sched.hb_range 1 (mem_Icc.2 ⟨le_rfl, by have := sched.hg_ge; omega⟩); omega
      have hpcut_ge : (7 : ℝ) * (n : ℝ) / 8 ≤ (p_cut : ℝ) := by
        have hfl : (⌊s_real * K_real⌋₊ : ℝ) ≤ s_real * K_real := Nat.floor_le (by positivity)
        have hsK : s_real * K_real ≤ (n : ℝ) / 8 := by nlinarith only [hs_hi, htk, hK_pos]
        have hle_n_r : (⌊s_real * K_real⌋₊ : ℝ) ≤ (n : ℝ) := hfl.trans (by linarith only [hsK, show (0 : ℝ) ≤ (n : ℝ) by positivity])
        have hle_n : ⌊s_real * K_real⌋₊ ≤ n := by exact_mod_cast hle_n_r
        rw [hp_cut_eq, Nat.cast_sub hle_n]; linarith only [hfl, hsK]
      have hD_small : (sched.D : ℝ) ≤ (n : ℝ) / 16 := by
        have h1 : 128 * K_real ≤ (n : ℝ) / 20 := by nlinarith only [ht_2560, htk, hK_pos]
        have h1000 : (1000 : ℝ) ≤ (n : ℝ) := (le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ)) (two_pow_mono_real (by omega))).trans hn_1000
        linarith only [hD_le, h1, h1000]
      have hsplit := Finset.card_filter_add_card_filter_not (s := Ico sched.D p_cut) (fun i => (P.loss ⊤ i : ℝ) ≤ 128 * K_real)
      have hsplit_r : ((availGates P K_real sched.D p_cut).card : ℝ) +
          (((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card : ℝ) =
          (p_cut : ℝ) - (sched.D : ℝ) := by
        have hnat : (availGates P K_real sched.D p_cut).card +
            ((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card = p_cut - sched.D := by
          simpa [availGates, Nat.card_Ico] using hsplit
        have hcast : ((availGates P K_real sched.D p_cut).card : ℝ) +
            (((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card : ℝ) =
            ((p_cut - sched.D : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [hcast, Nat.cast_sub hD_le_pcut]
      linarith only [hsplit_r, hbad_r, hpcut_ge, hD_small]
    set S_samp := (Icc 1 sched.g).biUnion (fun p => (Icc 1 (prepLevels sched.d p)).biUnion (posSets p))
    set S_rem := availGates P K_real (sched.b_start (sched.g + 1)) (sched.b_end (sched.g + 1))
    have hdiff_sub : availGates P K_real sched.D p_cut \ P_all.s ⊆ S_rem ∪ H_hold ∪ S_samp := by
      intro u hu; rw [mem_sdiff] at hu
      have hav := hu.1; rw [← (block_available_partition sched).2] at hav
      obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hav
      by_cases hpg : p = sched.g + 1
      · subst hpg; exact mem_union_left _ (mem_union_left _ hpu)
      · have hp_le : p ∈ Icc 1 sched.g := mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩
        have hu_lt_end : u < end_pos := by
          have h1 := sched_b_end_le_b_start sched (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) le_rfl
          have h2 := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.1
          unfold availGates at hpu; rw [mem_filter, mem_Ico] at hpu; omega
        cases hact_u : act u with
        | none =>
          have hord : u ∈ ((Icc 1 sched.g).biUnion (fun q => availGates P K_real (sched.b_start q) (sched.b_end q))).filter
              (fun x => act x = none) := mem_filter.2 ⟨mem_biUnion.2 ⟨p, hp_le, hpu⟩, hact_u⟩
          rw [← hunion_ord] at hord
          rcases mem_union.1 hord with hbi | hH
          · exact absurd (hPall_s.symm ▸ hbi) hu.2
          · exact mem_union_left _ (mem_union_right _ hH)
        | some _ =>
          have hsome : (act u).isSome = true := by rw [hact_u]; rfl
          exact mem_union_right _ ((hact_isSome u hu_lt_end).1 hsome)
    have hrem_le : (S_rem.card : ℝ) ≤ (n : ℝ) / 16 := by
      have hc : (S_rem.card : ℝ) = (sched.rem_size : ℝ) := by exact_mod_cast sched.hb_rem_card
      have hrub : (sched.rem_size : ℝ) ≤ s_real * K_real / 16 := sched.hrem_ub
      nlinarith only [hc, hrub, hs_hi, htk, hK_pos]
    have hH_le : (H_hold.card : ℝ) ≤ (n : ℝ) / 16 := by
      have h1 : (H_hold.card : ℝ) ≤ (sched.D : ℝ) := by exact_mod_cast hH_card.le
      have h3 : 128 * K_real ≤ (n : ℝ) / 20 := by nlinarith only [ht_2560, htk, hK_pos]
      have h1000 : (1000 : ℝ) ≤ (n : ℝ) := (le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ)) (two_pow_mono_real (by omega))).trans hn_1000
      linarith only [h1, hD_le, h3, h1000]
    have hS_samp_le : (S_samp.card : ℝ) ≤ (n : ℝ) / 16 := by
      have hnat : S_samp.card ≤ ∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), (posSets p j).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_biUnion_le)
      have hc1 : (S_samp.card : ℝ) ≤ ∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ) := by
        have hcast : (S_samp.card : ℝ) ≤ ∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), ((posSets p j).card : ℝ) := by exact_mod_cast hnat
        exact hcast.trans (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun j hj => by rw [(hpos_spec p hp j hj).1])
      have hc2 : (∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) ≤
          ∑ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ) * K_real :=
        Finset.sum_le_sum fun p hp => block_sampling_card_le hn_sched hs_pos sched hp
      have hL1_le_t : sched.L 1 ≤ t := by
        have h1 := sched.hL_eq 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)
        have hN1 : (sched.N_block 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := sched.hN1_half; omega : sched.N_block 1 ≤ n)
        rw [h1, div_le_iff₀ hK_pos]; linarith only [hN1, htk]
      have hgeom : (∑ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ)) ≤ 6 * t ^ (1 / 2 : ℝ) := by
        have hL_dec : ∀ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ) ≤
            (sched.L 1) ^ (1 / 2 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 2 : ℝ)) ^ (p - 1) := by
          intro p hp
          have hp1 := (mem_Icc.1 hp).1; have hpg := (mem_Icc.1 hp).2
          have hL_pow : sched.L p ≤ sched.L 1 * (2 / 3 : ℝ) ^ (p - 1) := by
            clear hp
            induction p with
            | zero => omega
            | succ m ihm =>
              by_cases hm0 : m = 0
              · subst hm0; simp
              · have h1 := ihm (by omega) (by omega)
                have h2 := sched.hscale m (by omega) (by omega)
                have h3 : sched.L (m + 1) ≤ (2 / 3 : ℝ) * sched.L m := by linarith only [h2]
                have hpow : (2 / 3 : ℝ) ^ (m + 1 - 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m - 1) := by
                  rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
                rw [hpow]; nlinarith only [h1, h3]
          have h1 := Real.rpow_le_rpow (sched_L_pos sched hs_pos p hp).le hL_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [Real.mul_rpow (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
              mul_comm ((p - 1 : ℕ) : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.rpow_natCast] at h1
          exact h1
        have hr_lt : (2 / 3 : ℝ) ^ (1 / 2 : ℝ) < 5 / 6 := by
          have h2 := Real.rpow_lt_rpow (by norm_num) (show (2 / 3 : ℝ) < (5 / 6 : ℝ) ^ (2 : ℕ) by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 6)] at h2; simpa using h2
        calc ∑ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ)
          _ ≤ ∑ p ∈ Icc 1 sched.g, (sched.L 1) ^ (1 / 2 : ℝ) * ((5 / 6 : ℝ)) ^ (p - 1) :=
              Finset.sum_le_sum fun p hp => (hL_dec p hp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hr_lt.le _) (Real.rpow_nonneg (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le _))
          _ = (sched.L 1) ^ (1 / 2 : ℝ) * ∑ p ∈ Icc 1 sched.g, (5 / 6 : ℝ) ^ (p - 1) := by rw [← Finset.mul_sum]
          _ ≤ (sched.L 1) ^ (1 / 2 : ℝ) * 6 := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le _)
              have hsum_eq : ∑ p ∈ Icc 1 sched.g, (5 / 6 : ℝ) ^ (p - 1) = ∑ k ∈ range sched.g, (5 / 6 : ℝ) ^ k := by
                apply Finset.sum_bij (fun p _ => p - 1)
                · intro p hp; rw [mem_Icc] at hp; rw [mem_range]; omega
                · intro p₁ hp₁ p₂ hp₂ heq; rw [mem_Icc] at hp₁ hp₂; omega
                · intro k hk; rw [mem_range] at hk; exact ⟨k + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
                · intro _ _; rfl
              rw [hsum_eq, geom_sum_eq (by norm_num : (5 / 6 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
              linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) sched.g]
          _ ≤ 6 * t ^ (1 / 2 : ℝ) := by
              have h1 := Real.rpow_le_rpow (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le hL1_le_t (by norm_num : (0 : ℝ) ≤ 1 / 2)
              linarith only [h1]
      have h6t : 6 * t ^ (1 / 2 : ℝ) ≤ t / 16 := by
        have ht_big : (96 : ℝ) ^ (2 : ℕ) ≤ t := by
          have h3 : (2 : ℝ) ^ (410 : ℕ) ≤ t / 8 := hs_410.trans hs_hi
          have h96 : (96 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (410 : ℕ) := le_trans (by norm_num : (96 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (14 : ℕ)) (two_pow_mono_real (by omega))
          have h96_t : (96 : ℝ) ^ (2 : ℕ) ≤ t / 8 := h96.trans h3
          linarith only [h96_t]
        have ht_half : (96 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
          have ha := Real.rpow_le_rpow (by positivity) ht_big (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 96)] at ha; simpa using ha
        have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add ht_pos]; norm_num
        nlinarith only [ht_half, hsq, Real.rpow_pos_of_pos ht_pos (1 / 2 : ℝ)]
      have hprod : (∑ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ) * K_real) ≤ (t / 16) * K_real := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hgeom.trans h6t) hK_pos.le
      nlinarith only [hc1, hc2, hprod, htk]
    have hPall_sub_av : P_all.s ⊆ availGates P K_real sched.D p_cut := fun u hu => (hPall_ord u hu).1
    have hcard_sdiff : (availGates P K_real sched.D p_cut).card - P_all.s.card ≤
        S_rem.card + H_hold.card + S_samp.card := by
      rw [← Finset.card_sdiff_of_subset hPall_sub_av]
      calc _ ≤ (S_rem ∪ H_hold ∪ S_samp).card := Finset.card_le_card hdiff_sub
        _ ≤ (S_rem ∪ H_hold).card + S_samp.card := Finset.card_union_le _ _
        _ ≤ _ := by linarith [Finset.card_union_le S_rem H_hold]
    have hcard_sdiff_r : ((availGates P K_real sched.D p_cut).card : ℝ) - (P_all.s.card : ℝ) ≤
        (S_rem.card : ℝ) + (H_hold.card : ℝ) + (S_samp.card : ℝ) := by
      rw [← Nat.cast_sub (Finset.card_le_card hPall_sub_av)]; exact_mod_cast hcard_sdiff
    linarith only [hav_ge, hcard_sdiff_r, hrem_le, hH_le, hS_samp_le]
  -- 9. Fourier 2^16-th moment bound
  have hcap_rg := global_fourier_moment_v4 hp_cut hn hs_lo hs_hi sched pt R_all hdisj_G
    (fun p hp => ⟨(hG_spec p hp).2.2.1, (hG_spec p hp).2.2.2.1, (hG_spec p hp).2.2.2.2.1,
      fun z hz => ((hG_spec p hp).2.2.2.2.2.2 z hz).1⟩)
    hP_card_ge hR_tot_nn hR_tot_le_t hR_nn hR_all_le_2R
    (fun h hh tr htr => by
      have hm := hrow_spec h hh tr htr
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, by simpa [one_div] using hm.2.2.2.2.2⟩)
    htarget
  -- 10. Package A := r_g.out.A, S := Finset.univ, x_out := x_out_g
  obtain ⟨x_out_g, hx_eq, hx_mem⟩ := hx_out_ex
  let S_univ : Finset r_g.out.A := Finset.univ
  have hw_eq : retainedWeight S_univ = r_g.out.w := by
    ext a; change retainedWeight Finset.univ a = prefixWeight a
    unfold retainedWeight prefixWeight; simp [Finset.card_univ]
  have hx_fun : (fun a => (x_out_g a : ℤ)) = r_g.out.x := funext fun a => (hx_eq a).symm
  have hLg_ge : s_real / 128 ≤ sched.L sched.g := sched.hL_g_lb
  have hLg_pos : 0 < sched.L sched.g := lt_of_lt_of_le (by positivity) hLg_ge
  have hLg_100 := sched_L_ge_pow100 sched hs_pos sched.g (mem_Icc.2 ⟨sched.hg_ge, le_rfl⟩)
  have hLg_400 : (2 : ℝ) ^ (400 : ℕ) ≤ sched.L sched.g := by
    have h400 : (2 : ℝ) ^ (400 : ℕ) ≤ (2 : ℝ) ^ (410 : ℕ) / 128 := by
      rw [le_div_iff₀ (by norm_num), show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, ← pow_add]; exact two_pow_mono_real (by omega)
    exact h400.trans ((div_le_div_of_nonneg_right hs_410 (by norm_num)).trans hLg_ge)
  have hug_ge : (400 : ℝ) ≤ logTwo (sched.L sched.g) := by
    have h2 := Real.log_le_log (by positivity) hLg_400; rw [Real.log_pow] at h2
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h2)
  set j_g := if sched.g = 1 then sched.d 1 else sched.d sched.g + 1
  have hj_ub : (j_g : ℝ) ≤ 4 * logTwo (sched.L sched.g) := by
    have ⟨_, _, _, hdg⟩ := canonD_specs (sched.L sched.g) hLg_100
    rw [← sched.hd_eq sched.g (mem_Icc.2 ⟨sched.hg_ge, le_rfl⟩)] at hdg
    dsimp only [j_g]; split_ifs with h1
    · rw [h1] at hdg hug_ge ⊢; unfold logTwo at hug_ge ⊢; linarith only [hdg, hug_ge]
    · push_cast; unfold logTwo at hug_ge ⊢; linarith only [hdg, hug_ge]
  refine ⟨s_pcut, r_g.out.A, r_g.out.inst, Classical.decEq _, S_univ, x_out_g,
    by rw [Finset.card_univ, hr_card.2.1]; exact lt_of_lt_of_le Nat.zero_lt_one (by
      have h2 := poolSize_ge K_real (sched.L sched.g) j_g
      have h3 : (1 : ℝ) ≤ (sched.L sched.g) ^ (1 / (32 * Real.sqrt (j_g : ℝ))) :=
        Real.one_le_rpow (le_trans (by norm_num) hLg_100) (by positivity)
      have h1 : (1 : ℝ) ≤ (poolSize K_real (sched.L sched.g) j_g : ℝ) := by nlinarith only [h2, h3, hK_ge1]
      exact_mod_cast h1),
    fun a _ => hs_end_sub_pcut (hx_mem a).1,
    ?_, ?_, ?_⟩
  · -- Small-set bound ≤ 1 / 8
    intro L hL
    rw [hw_eq, hx_fun]
    have hL_lt_D : L.card < sched.D := by rw [sched.hD_eq]; dsimp only [K_real, t] at hL; omega
    have h1 := hsmall_g L hL_lt_D
    have hj_pos : 0 < j_g := by
      have ⟨hd1, _, _, _⟩ := canonD_specs (sched.L 1) (sched_L_ge_pow100 sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩))
      rw [← sched.hd_eq 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)] at hd1
      dsimp only [j_g]; split_ifs <;> omega
    have hpool_ge : (2 : ℝ) ^ (28 : ℕ) * K_real ≤ (poolSize K_real (sched.L sched.g) j_g : ℝ) := by
      have h2 := poolSize_ge K_real (sched.L sched.g) j_g
      have hLg_eq : sched.L sched.g = (2 : ℝ) ^ (logTwo (sched.L sched.g)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * logTwo (sched.L sched.g) = Real.log (sched.L sched.g) := mul_div_cancel₀ _ hlog2.ne'
        rw [this, Real.exp_log hLg_pos]
      have hpow_ge : (2 : ℝ) ^ (28 : ℕ) ≤ (sched.L sched.g) ^ (1 / (32 * Real.sqrt (j_g : ℝ))) := by
        rw [hLg_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hsqrt_le : Real.sqrt (j_g : ℝ) ≤ 2 * Real.sqrt (logTwo (sched.L sched.g)) := by
          have h1 := Real.sqrt_le_sqrt hj_ub
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp] at h1
          exact h1
        have hlog_big : (2 : ℝ) ^ (40 : ℕ) ≤ logTwo (sched.L sched.g) := by
          have hs_pow : (2 : ℝ) ^ (⌈256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ)⌉₊) ≤ s_real :=
            (le_max_right _ _).trans ((le_max_right _ _).trans hs_lo)
          have hC40 : (2 : ℝ) ^ (40 : ℕ) + 7 ≤ 256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ) := by
            linarith [abs_nonneg (absCExp 102400 386), show (2 : ℝ) ^ (40 : ℕ) + 7 ≤ (2 : ℝ) ^ (90 : ℕ) by norm_num]
          have hceil_ge : 2 ^ 40 + 7 ≤ ⌈256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ)⌉₊ := by
            exact_mod_cast hC40.trans (Nat.le_ceil _)
          have hLg_240 : (2 : ℝ) ^ (2 ^ 40) ≤ sched.L sched.g := by
            have hpow_le : (2 : ℝ) ^ (2 ^ 40) * 128 ≤ (2 : ℝ) ^ (⌈256 * |absCExp 102400 386| + (2 : ℝ) ^ (90 : ℕ)⌉₊) := by
              rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) hceil_ge
            exact ((le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).2 (hpow_le.trans hs_pow)).trans hLg_ge
          have hlog := Real.log_le_log (by positivity) hLg_240; rw [Real.log_pow] at hlog
          have h : ((2 ^ 40 : ℕ) : ℝ) ≤ logTwo (sched.L sched.g) := (le_div_iff₀ hlog2).2 hlog
          rw [Nat.cast_pow, Nat.cast_ofNat] at h; exact h
        have hsqrt_big : (2 : ℝ) ^ (20 : ℕ) ≤ Real.sqrt (logTwo (sched.L sched.g)) := by
          rw [show (2 : ℝ) ^ (20 : ℕ) = Real.sqrt (((2 : ℝ) ^ (20 : ℕ)) ^ 2) by simp [Real.sqrt_sq]]
          apply Real.sqrt_le_sqrt; simpa [← pow_mul] using hlog_big
        have hsqrt_pos : 0 < Real.sqrt (j_g : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hj_pos)
        push_cast; rw [mul_one_div, le_div_iff₀ (by positivity)]
        have hsq : Real.sqrt (logTwo (sched.L sched.g)) * Real.sqrt (logTwo (sched.L sched.g)) = logTwo (sched.L sched.g) :=
          Real.mul_self_sqrt (by linarith only [hlog_big, show (0 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) by positivity])
        nlinarith only [hsqrt_le, hsqrt_big, hsq, Real.sqrt_nonneg (logTwo (sched.L sched.g))]
      nlinarith only [h2, hpow_ge, hK_pos]
    have hB0_le : (canonB0 K_real (sched.L sched.g) : ℝ) ≤ K_real + 2 := by
      unfold canonB0
      have hLg_ge1 : (1 : ℝ) ≤ sched.L sched.g := le_trans (by norm_num) hLg_100
      have h1 : K_real / (sched.L sched.g) ^ 2 ≤ K_real := div_le_self hK_pos.le (by nlinarith only [hLg_ge1])
      have h2 : (⌈K_real / (sched.L sched.g) ^ 2⌉₊ : ℝ) ≤ K_real + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h1])
      push_cast; exact max_le (by linarith only [hK_ge1]) (by linarith only [h2])
    have hL_r : (L.card : ℝ) ≤ 128 * K_real + 1 := by
      have : (L.card : ℝ) ≤ (⌈128 * K_real⌉₊ : ℝ) := by exact_mod_cast hL
      linarith [this, Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 128 * K_real)]
    have hnum : 16 * ((L.card : ℝ) + (canonB0 K_real (sched.L sched.g) : ℝ)) ≤ (1 / 8 : ℝ) * ((2 : ℝ) ^ (28 : ℕ) * K_real) := by
      nlinarith only [hL_r, hB0_le, hK_ge1]
    exact h1.trans ((div_le_iff₀ (lt_of_lt_of_le (by positivity) hpool_ge)).2 (by nlinarith only [hnum, hpool_ge]))
  · -- Self-convolution packing ≤ 1 / (K_real * (sched.L g)^(9/10))
    intro val
    have hcomb_eq : OriginalOuter.atom (prodWeight (retainedWeight S_univ) (retainedWeight S_univ))
        (fun ij => (x_out_g ij.1 : ℤ) + (x_out_g ij.2 : ℤ)) val =
        OriginalOuter.atom (r_g.out.combine r_g.out).w (r_g.out.combine r_g.out).x val := by
      have hx_pt : ∀ a, (x_out_g a : ℤ) = r_g.out.x a := fun a => (hx_eq a).symm
      simp_rw [hx_pt]; rw [hw_eq]; rfl
    rw [hcomb_eq]
    refine (hself_g val).trans ?_
    have h101_le : 2 * (1.01 : ℝ) ^ j_g ≤ (sched.L sched.g) ^ (1 / 10 : ℝ) := by
      have h1 : (1.01 : ℝ) ^ j_g ≤ (2 : ℝ) ^ ((j_g : ℝ) / 64) := by
        have hbase : (1.01 : ℝ) ≤ (2 : ℝ) ^ (1 / 64 : ℝ) := by
          have hb := Real.rpow_le_rpow (by norm_num) (show (1.01 : ℝ) ^ (64 : ℕ) ≤ 2 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 64)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1.01)] at hb; simpa using hb
        calc (1.01 : ℝ) ^ j_g
          _ ≤ ((2 : ℝ) ^ (1 / 64 : ℝ)) ^ j_g := pow_le_pow_left₀ (by norm_num) hbase j_g
          _ = (2 : ℝ) ^ ((j_g : ℝ) / 64) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
      have h2 : (2 : ℝ) ^ ((j_g : ℝ) / 64) ≤ (sched.L sched.g) ^ (1 / 16 : ℝ) := by
        have hLg_eq : sched.L sched.g = (2 : ℝ) ^ (logTwo (sched.L sched.g)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : Real.log 2 * logTwo (sched.L sched.g) = Real.log (sched.L sched.g) := mul_div_cancel₀ _ hlog2.ne'
          rw [this, Real.exp_log hLg_pos]
        rw [hLg_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith only [hj_ub]
      have h3 : (2 : ℝ) ≤ (sched.L sched.g) ^ (3 / 80 : ℝ) := by
        have ha := Real.rpow_le_rpow (by positivity) hLg_400 (by norm_num : (0 : ℝ) ≤ 3 / 80)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show ((400 : ℕ) : ℝ) * (3 / 80) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ha
        exact le_trans (by norm_num) ha
      have hmul : (sched.L sched.g) ^ (3 / 80 : ℝ) * (sched.L sched.g) ^ (1 / 16 : ℝ) = (sched.L sched.g) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hLg_pos]; norm_num
      nlinarith only [h1, h2, h3, hmul, Real.rpow_pos_of_pos hLg_pos (1 / 16 : ℝ)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsplit : (sched.L sched.g) ^ (9 / 10 : ℝ) * (sched.L sched.g) ^ (1 / 10 : ℝ) = sched.L sched.g := by
      rw [← Real.rpow_add hLg_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h101_le (by positivity : (0 : ℝ) ≤ K_real * (sched.L sched.g) ^ (9 / 10 : ℝ))
    nlinarith only [hmul, hsplit, hK_pos]
  · rw [hw_eq, hx_fun]; exact hcap_rg

end
end MultiplicationBudget.RollingFourier
