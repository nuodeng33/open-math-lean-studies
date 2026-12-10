import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite-dimensional ReLU divergence obstruction in MAIS O92

The labels are the addition table of `ZMod p`. The hypotheses on the limiting
profiles record the consequences of conservation, bounded loss and eventual
freezing in the divergence argument.
-/

open Filter Finset
open scoped BigOperators Topology

namespace MAIS.SingleNeuronSpectrum

noncomputable section

variable {p : ℕ} [NeZero p]

abbrev Profile (p : ℕ) := ZMod p → ℝ

def energy (X : Profile p) : ℝ := ∑ a, X a ^ 2

def minValue (X : Profile p) : ℝ := univ.inf' univ_nonempty X

def maxValue (X : Profile p) : ℝ := univ.sup' univ_nonempty X

def level (X : Profile p) (t : ℝ) : Finset (ZMod p) := by
  classical
  exact univ.filter fun a => X a = t

@[simp] theorem mem_level {X : Profile p} {t : ℝ} {a : ZMod p} :
    a ∈ level X t ↔ X a = t := by
  classical
  simp [level]

def Nonconstant (X : Profile p) : Prop := ¬ ∃ c, ∀ a, X a = c

theorem minValue_le (X : Profile p) (a : ZMod p) : minValue X ≤ X a :=
  inf'_le X (mem_univ a)

theorem le_maxValue (X : Profile p) (a : ZMod p) : X a ≤ maxValue X :=
  le_sup' X (mem_univ a)

theorem exists_eq_minValue (X : Profile p) : ∃ a, X a = minValue X := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty X
  exact ⟨a, ha.symm⟩

theorem exists_eq_maxValue (X : Profile p) : ∃ a, X a = maxValue X := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty X
  exact ⟨a, ha.symm⟩

/-- Conditions furnished by a limiting unit direction in the ReLU argument.
Equal coordinate sums express equal means because both blocks have size `p`. -/
structure LimitConditions (U V W : Profile p) : Prop where
  unitEnergy : energy U + energy V + energy W = 1
  balance : energy U + energy V = energy W
  inputSums : (∑ a, U a) = ∑ b, V b
  outputSum : ∑ c, W c = 0
  active : ∀ a b, 0 < U a + V b → W (a + b) = maxValue W
  freezeRow : ∀ a, U a + maxValue V < 0 → U a = 0
  freezeCol : ∀ b, V b + maxValue U < 0 → V b = 0

variable {U V W : Profile p}

theorem LimitConditions.swap (h : LimitConditions U V W) : LimitConditions V U W where
  unitEnergy := by simpa [add_comm (energy V) (energy U)] using h.unitEnergy
  balance := by simpa [add_comm (energy V) (energy U)] using h.balance
  inputSums := h.inputSums.symm
  outputSum := h.outputSum
  active b a hab := by simpa [add_comm] using h.active a b (by simpa [add_comm] using hab)
  freezeRow := h.freezeCol
  freezeCol := h.freezeRow

theorem LimitConditions.halfEnergy (h : LimitConditions U V W) :
    energy U + energy V = 1 / 2 ∧ energy W = 1 / 2 := by
  constructor <;> linarith [h.unitEnergy, h.balance]

theorem LimitConditions.outputNonconstant (h : LimitConditions U V W) : Nonconstant W := by
  rintro ⟨c, hc⟩
  have hsum := h.outputSum
  simp only [hc, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hc0 : c = 0 := (mul_eq_zero.mp hsum).resolve_left hp
  have hzero : energy W = 0 := by simp [energy, hc, hc0]
  linarith [h.halfEnergy.2]

private theorem no_full_column (h : LimitConditions U V W) (b : ZMod p) :
    ¬ ∀ a, 0 < U a + V b := by
  intro hab
  apply h.outputNonconstant
  refine ⟨maxValue W, fun c => ?_⟩
  simpa using h.active (c - b) b (hab (c - b))

theorem LimitConditions.minValue_neg (h : LimitConditions U V W) : minValue U < 0 := by
  by_contra! hmin
  have hU (a : ZMod p) : 0 ≤ U a := hmin.trans (minValue_le U a)
  have hV (b : ZMod p) : V b ≤ 0 := by
    by_contra! hb
    exact no_full_column h b fun a => add_pos_of_nonneg_of_pos (hU a) hb
  have hsumU : (∑ a, U a) = 0 := by
    apply le_antisymm
    · rw [h.inputSums]
      exact sum_nonpos fun b _ => hV b
    · exact sum_nonneg fun a _ => hU a
  have hsumV : (∑ b, -V b) = 0 := by rw [sum_neg_distrib, ← h.inputSums, hsumU, neg_zero]
  have hU0 (a : ZMod p) : U a = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i _ => hU i).mp hsumU a (mem_univ a)
  have hV0 (b : ZMod p) : V b = 0 :=
    neg_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => neg_nonneg.mpr (hV i)).mp
      hsumV b (mem_univ b))
  have hhalf := h.halfEnergy.1
  simp [energy, hU0, hV0] at hhalf

theorem LimitConditions.min_add_max_eq_zero (h : LimitConditions U V W) :
    minValue U + maxValue V = 0 := by
  obtain ⟨a, ha⟩ := exists_eq_minValue U
  obtain ⟨b, hb⟩ := exists_eq_maxValue V
  apply le_antisymm
  · by_contra! hpos
    apply no_full_column h b
    intro i
    linarith [minValue_le U i]
  · by_contra! hneg
    have ha0 := h.freezeRow a (by rwa [ha])
    linarith [h.minValue_neg]

theorem LimitConditions.extrema (h : LimitConditions U V W) :
    (minValue U = -maxValue V ∧ minValue U < 0) ∧
    (minValue V = -maxValue U ∧ minValue V < 0) := by
  exact ⟨⟨by linarith [h.min_add_max_eq_zero], h.minValue_neg⟩,
    ⟨by linarith [h.swap.min_add_max_eq_zero], h.swap.minValue_neg⟩⟩

theorem LimitConditions.inputNonconstant (h : LimitConditions U V W) : Nonconstant U := by
  rintro ⟨c, hc⟩
  obtain ⟨a, ha⟩ := exists_eq_minValue U
  obtain ⟨b, hb⟩ := exists_eq_maxValue U
  have hmin : minValue U = c := ha.symm.trans (hc a)
  have hmax : maxValue U = c := hb.symm.trans (hc b)
  linarith [h.minValue_neg, h.swap.minValue_neg, h.swap.min_add_max_eq_zero]

theorem LimitConditions.minMultiplicity (h : LimitConditions U V W) :
    p - (level W (maxValue W)).card ≤ (level U (minValue U)).card := by
  classical
  let nonmin := (univ : Finset (ZMod p)).filter fun a => ¬ U a = minValue U
  obtain ⟨b, hb⟩ := exists_eq_maxValue V
  have hcard : nonmin.card ≤ (level W (maxValue W)).card := by
    apply card_le_card_of_injOn (fun a => a + b)
    · intro a ha
      have hne : U a ≠ minValue U := (mem_filter.mp ha).2
      have hlt := lt_of_le_of_ne (minValue_le U a) hne.symm
      exact mem_level.mpr (h.active a b (by linarith [h.min_add_max_eq_zero]))
    · intro a _ a' _ haa'
      exact add_right_cancel haa'
  have htotal : (level U (minValue U)).card + nonmin.card = p := by
    simpa [level, nonmin, ZMod.card] using
      (filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (ZMod p)))
        (fun a => U a = minValue U))
  omega

/-- Frequency angle for the canonical representative of `k*a` modulo `p`. -/
def frequencyAngle (k a : ZMod p) : ℝ :=
  (2 * Real.pi) * ((k * a).val / (p : ℝ))

/-- A constant plus the real cosine and sine components of one Fourier class. -/
def sinusoid (k : ZMod p) (c A B : ℝ) : Profile p :=
  fun a => c + A * Real.cos (frequencyAngle k a) + B * Real.sin (frequencyAngle k a)

def InClass (k : ZMod p) (X : Profile p) : Prop :=
  ∃ c A B, X = sinusoid k c A B

private theorem frequencyAngle_mem_Ico (k a : ZMod p) :
    frequencyAngle k a ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hval : ((k * a).val : ℝ) < (p : ℝ) := by exact_mod_cast ZMod.val_lt (k * a)
  have hπ := Real.two_pi_pos
  refine ⟨mul_nonneg hπ.le (div_nonneg (Nat.cast_nonneg _) hp.le), ?_⟩
  rw [zero_add]
  exact mul_lt_of_lt_one_right hπ ((div_lt_one hp).2 hval)

private theorem frequencyPoint_injective [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) :
    Function.Injective fun a => (Real.cos (frequencyAngle k a), Real.sin (frequencyAngle k a)) := by
  intro a b hab
  have hangle := Real.Angle.cos_sin_inj (congrArg Prod.fst hab) (congrArg Prod.snd hab)
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have heq : frequencyAngle k a = frequencyAngle k b :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (frequencyAngle_mem_Ico k a)
      (frequencyAngle_mem_Ico k b)).mp hangle
  have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hv : ((k * a).val : ℝ) = ((k * b).val : ℝ) := by
    have hdiv := (mul_right_inj' hπ).mp heq
    exact (div_left_inj' hp).mp hdiv
  exact mul_left_cancel₀ hk (ZMod.val_injective p (by exact_mod_cast hv))

private theorem unitCircle_projection_bound
    {α : Type*} [Fintype α] (x y : α → ℝ)
    (hinj : Function.Injective fun i => (x i, y i))
    (hunit : ∀ i, x i ^ 2 + y i ^ 2 = 1)
    {A B c t : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    ((univ : Finset α).filter (fun i => c + A * x i + B * y i = t)).card ≤ 2 := by
  classical
  let orthogonal := fun i => -B * x i + A * y i
  have hpos : 0 < A ^ 2 + B ^ 2 := by
    rcases hAB with hA | hB
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hA) (sq_nonneg B)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg A) (sq_pos_of_ne_zero hB)
  have hsameSquare (i : α) (hi : c + A * x i + B * y i = t) :
      orthogonal i ^ 2 = A ^ 2 + B ^ 2 - (t - c) ^ 2 := by
    have hvalue : A * x i + B * y i = t - c := by linarith
    calc
      orthogonal i ^ 2 = (A ^ 2 + B ^ 2) * (x i ^ 2 + y i ^ 2) -
          (A * x i + B * y i) ^ 2 := by dsimp [orthogonal]; ring
      _ = _ := by rw [hunit, hvalue, mul_one]
  have hsame (i j : α) (hi : c + A * x i + B * y i = t)
      (hj : c + A * x j + B * y j = t) (horth : orthogonal i = orthogonal j) :
      i = j := by
    have hdx : A * (x i - x j) + B * (y i - y j) = 0 := by
      linear_combination hi - hj
    have hdy : -B * (x i - x j) + A * (y i - y j) = 0 := by
      dsimp [orthogonal] at horth
      linear_combination horth
    have hx : (A ^ 2 + B ^ 2) * (x i - x j) = 0 := by
      linear_combination A * hdx - B * hdy
    have hy : (A ^ 2 + B ^ 2) * (y i - y j) = 0 := by
      linear_combination B * hdx + A * hdy
    exact hinj (Prod.ext
      (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hpos.ne'))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hpos.ne')))
  by_contra! hcard
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := two_lt_card.mp hcard
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hl' := (mem_filter.mp hl).2
  have hjSign := sq_eq_sq_iff_eq_or_eq_neg.mp ((hsameSquare j hj').trans (hsameSquare i hi').symm)
  have hlSign := sq_eq_sq_iff_eq_or_eq_neg.mp ((hsameSquare l hl').trans (hsameSquare i hi').symm)
  rcases hjSign with hjEq | hjEq
  · exact hij (hsame j i hj' hi' hjEq).symm
  rcases hlSign with hlEq | hlEq
  · exact hil (hsame l i hl' hi' hlEq).symm
  exact hjl (hsame j l hj' hl' (hjEq.trans hlEq.symm))

theorem sinusoid_level_card_le_two [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0)
    {c A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) (t : ℝ) :
    (level (sinusoid k c A B) t).card ≤ 2 := by
  classical
  exact unitCircle_projection_bound
    (fun i => Real.cos (frequencyAngle k i)) (fun i => Real.sin (frequencyAngle k i))
    (frequencyPoint_injective hk) (fun i => Real.cos_sq_add_sin_sq _) hAB

theorem InClass.level_card_le_two [Fact p.Prime] {k : ZMod p} (hX : InClass k U)
    (hk : k ≠ 0) (hU : Nonconstant U) (t : ℝ) : (level U t).card ≤ 2 := by
  obtain ⟨c, A, B, rfl⟩ := hX
  apply sinusoid_level_card_le_two hk _ t
  by_contra! h
  exact hU ⟨c, by simp [sinusoid, h.1, h.2]⟩

/-- The limiting profiles cannot all lie in a single nonzero real Fourier class. -/
theorem LimitConditions.no_single_frequency [Fact p.Prime] (h : LimitConditions U V W)
    (hp : 5 ≤ p) {k : ZMod p} (hk : k ≠ 0) :
    ¬ (InClass k U ∧ InClass k V ∧ InClass k W) := by
  rintro ⟨hU, _, hW⟩
  have hmax := hW.level_card_le_two hk h.outputNonconstant (maxValue W)
  have hmin := hU.level_card_le_two hk h.inputNonconstant (minValue U)
  have hcard := h.minMultiplicity
  omega

def normalize (r : ℝ) (X : Profile p) : Profile p :=
  fun a => X a * r⁻¹

private theorem sum_normalize (r : ℝ) (X : Profile p) :
    (∑ a, normalize r X a) = (∑ a, X a) * r⁻¹ := by
  simp only [normalize, sum_mul]

private theorem energy_normalize (r : ℝ) (X : Profile p) :
    energy (normalize r X) = energy X * r⁻¹ ^ 2 := by
  simp only [energy, normalize, mul_pow, sum_mul]

def gate (u v : Profile p) (a b : ZMod p) : ℝ :=
  max 0 (u a + v b)

/-- Cross-entropy of the cell with target label `a+b` and logits `gate(a,b) * w`. -/
def cellLoss (u v w : Profile p) (a b : ZMod p) : ℝ :=
  Real.log (∑ c, Real.exp (gate u v a b * w c)) - gate u v a b * w (a + b)

/-- Unaveraged full-table cross-entropy. -/
def tableLoss (u v w : Profile p) : ℝ := ∑ a, ∑ b, cellLoss u v w a b

theorem cellLoss_lower (u v w : Profile p) (a b c : ZMod p) :
    gate u v a b * (w c - w (a + b)) ≤ cellLoss u v w a b := by
  have hlogit : Real.exp (gate u v a b * w c) ≤ ∑ j, Real.exp (gate u v a b * w j) :=
    single_le_sum (f := fun j => Real.exp (gate u v a b * w j))
      (fun j _ => (Real.exp_pos _).le) (mem_univ c)
  have hlog := Real.log_le_log (Real.exp_pos _) hlogit
  rw [Real.log_exp] at hlog
  unfold cellLoss
  rw [mul_sub]
  linarith

theorem cellLoss_nonneg (u v w : Profile p) (a b : ZMod p) :
    0 ≤ cellLoss u v w a b := by
  simpa using cellLoss_lower u v w a b (a + b)

theorem cellLoss_le_tableLoss (u v w : Profile p) (a b : ZMod p) :
    cellLoss u v w a b ≤ tableLoss u v w := by
  calc
    cellLoss u v w a b ≤ ∑ j, cellLoss u v w a j :=
      single_le_sum (fun j _ => cellLoss_nonneg u v w a j) (mem_univ b)
    _ ≤ tableLoss u v w :=
      single_le_sum (fun i _ => sum_nonneg fun j _ => cellLoss_nonneg u v w i j) (mem_univ a)

/-- Prelimit constraints for a real-time trajectory. The loss bound is on the
unaveraged full table. Freezing is expressed along the entire eventual tail. -/
structure TrajectoryConditions
    (R : ℝ → ℝ) (u v w : ℝ → Profile p)
    (meanDifference outputTotal normDifference lossBound : ℝ) : Prop where
  scale : ∀ t, energy (u t) + energy (v t) + energy (w t) = R t ^ 2
  inputConservation : ∀ t, (∑ a, u t a) - (∑ b, v t b) = meanDifference
  outputConservation : ∀ t, ∑ c, w t c = outputTotal
  normConservation : ∀ t, energy (u t) + energy (v t) - energy (w t) = normDifference
  lossBounded : ∀ t, tableLoss (u t) (v t) (w t) ≤ lossBound
  freezeRow : ∀ a, (∀ᶠ t in atTop, ∀ b, u t a + v t b < 0) →
    ∃ value, ∀ᶠ t in atTop, u t a = value
  freezeCol : ∀ b, (∀ᶠ t in atTop, ∀ a, u t a + v t b < 0) →
    ∃ value, ∀ᶠ t in atTop, v t b = value

/-- Coordinatewise convergence of a rescaled profile along real time. -/
def DirectionLimit (R : ℝ → ℝ) (x : ℝ → Profile p) (X : Profile p) : Prop :=
  ∀ a, Tendsto (fun t => normalize (R t) (x t) a) atTop (𝓝 (X a))

private theorem DirectionLimit.sum {R : ℝ → ℝ} {x : ℝ → Profile p} {X : Profile p}
    (h : DirectionLimit R x X) :
    Tendsto (fun t => ∑ a, normalize (R t) (x t) a) atTop (𝓝 (∑ a, X a)) :=
  tendsto_finset_sum univ fun a _ => h a

private theorem DirectionLimit.energy {R : ℝ → ℝ} {x : ℝ → Profile p} {X : Profile p}
    (h : DirectionLimit R x X) :
    Tendsto (fun t => energy (normalize (R t) (x t))) atTop (𝓝 (energy X)) :=
  tendsto_finset_sum univ fun a _ => (h a).pow 2

private theorem normalized_inactive_freezes {R : ℝ → ℝ} {u v : ℝ → Profile p}
    (hR : Tendsto R atTop atTop) (hU : DirectionLimit R u U) (hV : DirectionLimit R v V)
    (a : ZMod p) (hneg : U a + maxValue V < 0)
    (hfreeze : (∀ᶠ t in atTop, ∀ b, u t a + v t b < 0) →
      ∃ value, ∀ᶠ t in atTop, u t a = value) :
    U a = 0 := by
  have hnegative : ∀ᶠ t in atTop, ∀ b, u t a + v t b < 0 := by
    apply eventually_all.mpr
    intro b
    have hb : U a + V b < 0 :=
      (add_le_add_left (le_maxValue V b) (U a)).trans_lt hneg
    filter_upwards [hR.eventually_gt_atTop 0, ((hU a).add (hV b)).eventually_lt_const hb]
      with t hpos ht
    have hmul : (u t a + v t b) * (R t)⁻¹ < 0 := by
      simpa only [normalize, add_mul] using ht
    exact neg_of_mul_neg_left hmul (inv_nonneg.mpr hpos.le)
  obtain ⟨value, hvalue⟩ := hfreeze hnegative
  have hinv := tendsto_inv_atTop_zero.comp hR
  have hlim : Tendsto (fun t => normalize (R t) (u t) a) atTop (𝓝 0) := by
    have hconstant : Tendsto (fun t => value * (R t)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul value
    apply hconstant.congr'
    filter_upwards [hvalue] with t ht
    simp [normalize, ht]
  exact tendsto_nhds_unique (hU a) hlim

/-- The finite-dimensional conditions follow from the prelimit conservation,
cell bounds and freezing laws, with diverging scale and a converging direction. -/
theorem TrajectoryConditions.limitConditions
    {R : ℝ → ℝ} {u v w : ℝ → Profile p}
    {meanDifference outputTotal normDifference lossBound : ℝ}
    (h : TrajectoryConditions R u v w meanDifference outputTotal normDifference lossBound)
    (hR : Tendsto R atTop atTop)
    (hU : DirectionLimit R u U) (hV : DirectionLimit R v V) (hW : DirectionLimit R w W) :
    LimitConditions U V W := by
  have hinv := tendsto_inv_atTop_zero.comp hR
  have hs (x : ℝ) : Tendsto (fun t => x * (R t)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul x
  have hs2 (x : ℝ) : Tendsto (fun t => x * (R t)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (hinv.pow 2).const_mul x
  constructor
  · apply tendsto_nhds_unique ((hU.energy.add hV.energy).add hW.energy)
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    apply hone.congr'
    filter_upwards [hR.eventually_gt_atTop 0] with t ht
    symm
    rw [energy_normalize, energy_normalize, energy_normalize, ← add_mul, ← add_mul,
      h.scale, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
  · apply sub_eq_zero.mp
    apply tendsto_nhds_unique ((hU.energy.add hV.energy).sub hW.energy)
    apply (hs2 normDifference).congr'
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [energy_normalize, energy_normalize, energy_normalize, ← add_mul, ← sub_mul,
      h.normConservation]
  · apply sub_eq_zero.mp
    apply tendsto_nhds_unique (hU.sum.sub hV.sum)
    apply (hs meanDifference).congr'
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [sum_normalize, sum_normalize, ← sub_mul, h.inputConservation]
  · apply tendsto_nhds_unique hW.sum
    apply (hs outputTotal).congr'
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [sum_normalize, h.outputConservation]
  · intro a b hab
    obtain ⟨c, hc⟩ := exists_eq_maxValue W
    have hpos := ((hU a).add (hV b)).eventually_const_lt hab
    have hprod := ((hU a).add (hV b)).mul ((hW c).sub (hW (a + b)))
    have hle := le_of_tendsto_of_tendsto hprod (hs2 lossBound) (by
      filter_upwards [hpos, hR.eventually_gt_atTop 0] with t ht hrt
      have hgate : 0 < u t a + v t b := by
        have hmul : 0 < (u t a + v t b) * (R t)⁻¹ := by
          simpa only [normalize, add_mul] using ht
        exact (mul_pos_iff_of_pos_right (inv_pos.mpr hrt)).mp hmul
      have hcell := (cellLoss_lower (u t) (v t) (w t) a b c).trans
        ((cellLoss_le_tableLoss (u t) (v t) (w t) a b).trans (h.lossBounded t))
      rw [gate, max_eq_right hgate.le] at hcell
      simpa only [normalize, ← add_mul, ← sub_mul, mul_mul_mul_comm, ← pow_two] using
        mul_le_mul_of_nonneg_right hcell (sq_nonneg (R t)⁻¹))
    have hdiff := nonpos_of_mul_nonpos_right hle hab
    linarith [le_maxValue W (a + b)]
  · intro a ha
    exact normalized_inactive_freezes hR hU hV a ha (h.freezeRow a)
  · intro b hb
    exact normalized_inactive_freezes hR hV hU b hb
      (fun htail => h.freezeCol b (by simpa only [add_comm] using htail))

theorem TrajectoryConditions.no_single_frequency [Fact p.Prime]
    {R : ℝ → ℝ} {u v w : ℝ → Profile p}
    {meanDifference outputTotal normDifference lossBound : ℝ}
    (h : TrajectoryConditions R u v w meanDifference outputTotal normDifference lossBound)
    (hR : Tendsto R atTop atTop)
    (hU : DirectionLimit R u U) (hV : DirectionLimit R v V) (hW : DirectionLimit R w W)
    (hp : 5 ≤ p) {k : ZMod p} (hk : k ≠ 0) :
    ¬ (InClass k U ∧ InClass k V ∧ InClass k W) :=
  (h.limitConditions hR hU hV hW).no_single_frequency hp hk

end

end MAIS.SingleNeuronSpectrum

#print axioms MAIS.SingleNeuronSpectrum.LimitConditions.halfEnergy
#print axioms MAIS.SingleNeuronSpectrum.LimitConditions.outputNonconstant
#print axioms MAIS.SingleNeuronSpectrum.LimitConditions.extrema
#print axioms MAIS.SingleNeuronSpectrum.LimitConditions.minMultiplicity
#print axioms MAIS.SingleNeuronSpectrum.sinusoid_level_card_le_two
#print axioms MAIS.SingleNeuronSpectrum.LimitConditions.no_single_frequency
#print axioms MAIS.SingleNeuronSpectrum.cellLoss_lower
#print axioms MAIS.SingleNeuronSpectrum.TrajectoryConditions.limitConditions
#print axioms MAIS.SingleNeuronSpectrum.TrajectoryConditions.no_single_frequency
