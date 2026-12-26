import SegmentTransfer.JointRank
import SegmentTransfer.JointRankEnd

/-!
# `η`-Rescaled Block-Triangular Rank Lemma & Full-Rank Assembly

Proves the pure algebraic `η`-rescaling theorem (`eta_scaled_span`) from
`SEGMENT-TRANSFER.md` lines 303–316, plus the common-`(α*, β*)` polynomial
combinator (`exists_common_ab`) using `AlgebraCore.mvPolynomial_exists_eval_ne_zero`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open Polynomial
open MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateVerify

noncomputable section

/-- Pure `η`-rescaling surjectivity lemma:
given a start-offset map `z : Fin n → ℕ` (with `∀ j, z j ≤ R`) and vectors
`col : Fin n → (Fin n → ℝ)` such that:
1. `col j d = 0` whenever `z d < z j` (no bleed into earlier start levels),
2. for every level `t`, the diagonal block `(d, j) ↦ col j d` restricted to
   `{ x | z x = t }` is injective (equivalently, invertible),
there exists `η : ℝ` with `η ≠ 0` such that the `η`-scaled matrix
`(d, j) ↦ η ^ (R - z j) * col j d` is invertible (hence surjective). -/
theorem eta_scaled_det_ne_zero {n R : ℕ} (z : Fin n → ℕ) (hzR : ∀ j, z j ≤ R)
    (col : Fin n → Fin n → ℝ)
    (hno_early : ∀ d j : Fin n, z d < z j → col j d = 0)
    (hblock_inj : ∀ (t : ℕ) (c : Fin n → ℝ),
      (∀ j, z j ≠ t → c j = 0) →
      (∀ d, z d = t → ∑ j : Fin n, col j d * c j = 0) →
      ∀ j, c j = 0) :
    ∃ η : ℝ, η ≠ 0 ∧
      (Matrix.of fun d j : Fin n => η ^ (R - z j) * col j d).det ≠ 0 := by
  -- Build the polynomial matrix M d j = if z j ≤ z d then C (col j d) * X^(z d - z j) else 0
  let M : Matrix (Fin n) (Fin n) ℝ[X] :=
    Matrix.of fun d j =>
      if z j ≤ z d then C (col j d) * (X : ℝ[X]) ^ (z d - z j) else 0
  -- At η = 0, M_0 d j = if z d = z j then col j d else 0
  have hM0_apply : ∀ d j : Fin n,
      (M.map (Polynomial.eval 0)) d j = if z d = z j then col j d else 0 := by
    intro d j
    simp only [Matrix.map_apply, M, Matrix.of_apply]
    by_cases hle : z j ≤ z d
    · rw [ite_eq_left hle]
      by_cases heq : z d = z j
      · rw [ite_eq_left heq, heq, Nat.sub_self, pow_zero, mul_one, eval_C]
      · have hpos : 0 < z d - z j := by omega
        rw [ite_eq_right heq, eval_mul, eval_C, eval_pow, eval_X, zero_pow hpos.ne', mul_zero]
    · rw [ite_eq_right hle, eval_zero, ite_eq_right (by omega)]
  -- Show (M.map (eval 0)).det ≠ 0 by checking trivial kernel level-by-level
  have hdet0 : (M.map (Polynomial.eval 0)).det ≠ 0 := by
    intro hd0
    obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    apply hc_ne
    funext j0
    let t := z j0
    let ct : Fin n → ℝ := fun j => if z j = t then c j else 0
    have hct_zero : ∀ j, ct j = 0 := by
      refine hblock_inj t ct (fun j hj => ite_eq_right hj) (fun d hd => ?_)
      have hrow := congrFun hc_zero d
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hM0_apply] at hrow
      rw [← hrow]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ct]
      by_cases hjt : z j = t
      · rw [ite_eq_left hjt, ite_eq_left (by omega)]
      · rw [ite_eq_right hjt, mul_zero, ite_eq_right (by omega), zero_mul]
    have := hct_zero j0
    simpa [ct, t] using this
  -- Apply exists_ne_zero_det_ne_zero to get η ≠ 0 with (M.map (eval η)).det ≠ 0
  obtain ⟨η, hη_ne, hdetη⟩ := exists_ne_zero_det_ne_zero M hdet0
  refine ⟨η, hη_ne, ?_⟩
  -- Relate A(η) = diag(η^{R - z d}) * M(η)
  let Aη : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun d j => η ^ (R - z j) * col j d
  let Dη : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun d => η ^ (R - z d)
  have hfac : Aη = Dη * M.map (Polynomial.eval η) := by
    ext d j
    simp only [Aη, Dη, Matrix.of_apply, Matrix.diagonal_mul, Matrix.map_apply, M]
    by_cases hle : z j ≤ z d
    · rw [ite_eq_left hle, eval_mul, eval_C, eval_pow, eval_X]
      have hexp : R - z d + (z d - z j) = R - z j := by have := hzR d; have := hzR j; omega
      calc η ^ (R - z j) * col j d
          = η ^ (R - z d + (z d - z j)) * col j d := by rw [hexp]
        _ = η ^ (R - z d) * (col j d * η ^ (z d - z j)) := by rw [pow_add]; ring
    · rw [ite_eq_right hle, eval_zero, mul_zero, hno_early d j (by omega), mul_zero]
  change Aη.det ≠ 0
  rw [hfac, Matrix.det_mul]
  refine mul_ne_zero ?_ hdetη
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun d _ => pow_ne_zero _ hη_ne

/-- Helper: given a finite family of `MvPolynomial (Fin 2) ℝ` each nonzero at some point,
there exists a single common point `(α, β) : ℝ × ℝ` where all of them are nonzero. -/
theorem exists_common_ab {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin 2) ℝ)
    (hne : ∀ j : ι, ∃ x : Fin 2 → ℝ, MvPolynomial.eval x (P j) ≠ 0) :
    ∃ x : Fin 2 → ℝ, ∀ j : ι, MvPolynomial.eval x (P j) ≠ 0 := by
  have hprod_ne : (∏ j : ι, P j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_
    obtain ⟨x, hx⟩ := hne j
    exact hx (by simp [h0])
  obtain ⟨x, hx⟩ := mvPolynomial_exists_eval_ne_zero hprod_ne
  refine ⟨x, fun j => ?_⟩
  rw [map_prod] at hx
  exact Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ j)

/-! ## Section 2: Exact Tangent of `diagPiecePoly` and `diagFree` -/

private lemma jrf_tangent_zero {σ : Type*} [Fintype σ] (v : Point σ) :
    tangent (0 : (Param σ)[X]) v = 0 := by
  ext d
  simp [coeff_tangent, Circuit.slope]

private lemma jrf_tangent_sum {σ : Type*} [Fintype σ] {ι : Type*} (s : Finset ι)
    (f : ι → (Param σ)[X]) (v : Point σ) :
    tangent (∑ x ∈ s, f x) v = ∑ x ∈ s, tangent (f x) v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact jrf_tangent_zero v
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tangent_add, ih]

private lemma jrf_tangent_smul_X {σ : Type*} [Fintype σ] (e : σ) (Q : (Param σ)[X])
    (v : Point σ) :
    tangent ((MvPolynomial.X e : Param σ) • Q) v = C (v e) * baseVal Q := by
  rw [smul_eq_C_mul, tangent_mul]
  have hbC : baseVal (C (MvPolynomial.X e : Param σ)) = 0 := by
    ext d; simp [coeff_baseVal, coeff_C]; split_ifs <;> simp
  have htC : tangent (C (MvPolynomial.X e : Param σ)) v = C (v e) := by
    ext d; simp [coeff_tangent, coeff_C]; split_ifs <;> simp [slope_X, slope_zero]
  rw [hbC, htC, zero_mul, zero_add, mul_comm]

private lemma coeff_baseVal_diagBasis_div {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hM : 0 < repeats m i) (j d : ℕ) :
    (baseVal (diagBasis m i spec j)).coeff d = if d / repeats m i = j then 1 else 0 := by
  rw [coeff_baseVal_diagBasis]
  have hiff : (j * repeats m i ≤ d ∧ d < (j + 1) * repeats m i) ↔ d / repeats m i = j := by
    have hdiv := Nat.div_add_mod d (repeats m i)
    have hmod := Nat.mod_lt d hM
    constructor
    · intro ⟨h1, h2⟩
      exact Nat.div_eq_of_lt_le h1 (by simpa [add_mul, one_mul] using h2)
    · intro heq
      subst heq
      exact ⟨Nat.div_mul_le_self d (repeats m i), by nlinarith⟩
  simp [hiff]

/-- Exact coefficient of `tangent (diagPiecePoly c step l) v`:
at any `d < chunkPieceW m i c.val step`, it equals `v (diagPiece c step l ⟨d / M, _⟩)`. -/
lemma coeff_tangent_diagPiecePoly {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hM : 0 < repeats m i) (c : Fin (S m)) (step : Fin (tail m + 1))
    (hw : chunkPieceW m i c.val step ≤ W m i) (l : Fin (repeats m i))
    (v : Point (ParamIdx m i spec)) (d : ℕ) (hd : d < chunkPieceW m i c.val step) :
    (tangent (diagPiecePoly m i spec c step l) v).coeff d =
      v (ParamIdx.diagPiece c step l ⟨d / repeats m i,
        Nat.lt_succ_of_le (Nat.div_le_div_right (le_trans (le_of_lt hd) hw))⟩) := by
  unfold diagPiecePoly
  rw [jrf_tangent_sum, finsetSum_coeff]
  let j0 : Fin (W m i / repeats m i + 1) :=
    ⟨d / repeats m i, Nat.lt_succ_of_le (Nat.div_le_div_right (le_trans (le_of_lt hd) hw))⟩
  have hj0_lt : j0.val * repeats m i < chunkPieceW m i c.val step :=
    lt_of_le_of_lt (Nat.div_mul_le_self d (repeats m i)) hd
  rw [Finset.sum_eq_single j0]
  · rw [ite_eq_left hj0_lt, jrf_tangent_smul_X, coeff_C_mul,
        coeff_baseVal_diagBasis_div hM j0.val d, ite_eq_left rfl, mul_one]
  · intro j _ hne
    by_cases hj : j.val * repeats m i < chunkPieceW m i c.val step
    · rw [ite_eq_left hj, jrf_tangent_smul_X, coeff_C_mul,
          coeff_baseVal_diagBasis_div hM j.val d,
          ite_eq_right (fun heq => hne (Fin.ext heq.symm)), mul_zero]
    · rw [ite_eq_right hj, jrf_tangent_zero, coeff_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Exact coefficient of `tangent (diagFree c l) v` at any `d < U m i`. -/
lemma coeff_tangent_diagFree {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hM : 0 < repeats m i) (c : Fin (S m)) (l : Fin (repeats m i))
    (v : Point (ParamIdx m i spec)) (d : ℕ) (hd : d < U m i) :
    (tangent (∑ j : Fin (U m i / repeats m i + 1),
      if j.val * repeats m i < U m i then
        (MvPolynomial.X (ParamIdx.diagFree c l j) : Param (ParamIdx m i spec)) •
          diagBasis m i spec j.val
      else 0) v).coeff d =
      v (ParamIdx.diagFree c l ⟨d / repeats m i,
        Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hd))⟩) := by
  rw [jrf_tangent_sum, finsetSum_coeff]
  let j0 : Fin (U m i / repeats m i + 1) :=
    ⟨d / repeats m i, Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hd))⟩
  have hj0_lt : j0.val * repeats m i < U m i :=
    lt_of_le_of_lt (Nat.div_mul_le_self d (repeats m i)) hd
  rw [Finset.sum_eq_single j0]
  · rw [ite_eq_left hj0_lt, jrf_tangent_smul_X, coeff_C_mul,
        coeff_baseVal_diagBasis_div hM j0.val d, ite_eq_left rfl, mul_one]
  · intro j _ hne
    by_cases hj : j.val * repeats m i < U m i
    · rw [ite_eq_left hj, jrf_tangent_smul_X, coeff_C_mul,
          coeff_baseVal_diagBasis_div hM j.val d,
          ite_eq_right (fun heq => hne (Fin.ext heq.symm)), mul_zero]
    · rw [ite_eq_right hj, jrf_tangent_zero, coeff_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-! ## Section 3A: Two-Point `theta` Interpolation & Direct `top`/`gap` Coordinates -/

/-- For any two distinct copy indices `l₁ ≠ l₂`, there exist `(α, β) : ℝ × ℝ`
such that `theta α β l₁ = 1` and `theta α β l₂ = 0`. -/
lemma exists_ab_theta_one_zero {l₁ l₂ : ℕ} (hne : l₁ ≠ l₂) :
    ∃ α β : ℝ, theta α β l₁ = 1 ∧ theta α β l₂ = 0 := by
  have hpow_ne : (2 : ℝ) ^ l₁ ≠ (2 : ℝ) ^ l₂ := by
    intro heq
    exact hne (Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast heq))
  have hsub_ne : (2 : ℝ) ^ l₁ - (2 : ℝ) ^ l₂ ≠ 0 := sub_ne_zero.mpr hpow_ne
  refine ⟨1 / ((2 : ℝ) ^ l₁ - (2 : ℝ) ^ l₂),
          -(2 : ℝ) ^ l₂ / ((2 : ℝ) ^ l₁ - (2 : ℝ) ^ l₂), ?_, ?_⟩
  · unfold theta; field_simp [hsub_ne]; ring
  · unfold theta; field_simp [hsub_ne]; ring

/-- Pure `top` summand: turning on only `ParamIdx.top` hits every coefficient in
`[free m i + rows m * H m i, R m i]` identically. -/
lemma coeff_top_term {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hhi : free m i + rows m * H m i ≤ R m i)
    (v : Point (ParamIdx m i spec)) (d : ℕ) (hd : d ≤ R m i) :
    ((X : ℝ[X]) ^ (free m i + rows m * H m i) *
      ∑ j : Fin (R m i + 1 - (free m i + rows m * H m i)),
        C (v (ParamIdx.top ⟨free m i + rows m * H m i + j.val, by omega⟩)) *
          (X : ℝ[X]) ^ j.val).coeff d =
      if free m i + rows m * H m i ≤ d then v (ParamIdx.top ⟨d, Nat.lt_succ_of_le hd⟩)
      else 0 := by
  set base := free m i + rows m * H m i
  rw [coeff_X_pow_mul']
  by_cases hge : base ≤ d
  · rw [ite_eq_left hge, ite_eq_left hge, finsetSum_coeff]
    let j0 : Fin (R m i + 1 - base) := ⟨d - base, by omega⟩
    rw [Finset.sum_eq_single j0]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
      have heq : base + j0.val = d := by dsimp only [j0]; omega
      congr 2; exact Fin.ext heq
    · intro j _ hne
      rw [coeff_C_mul, coeff_X_pow,
          ite_eq_right (fun heq => hne (Fin.ext heq.symm)), mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [ite_eq_right hge, ite_eq_right hge]

/-- Pure `gap` summand at `(y, l)`: hits every coefficient in
`[free + H*y + l*rowLength + rowTotalLoad y, free + H*y + (l+1)*rowLength)` identically. -/
lemma coeff_gap_term_single {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (y : Fin (rows m)) (l : Fin (repeats m i))
    (v : Point (ParamIdx m i spec)) (d : ℕ) :
    ((X : ℝ[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) *
      ∑ j : Fin (rowLength m i - rowTotalLoad m i y),
        C (v (ParamIdx.gap y l ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩)) *
          (X : ℝ[X]) ^ j.val).coeff d =
      if h : free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y ≤ d ∧
              d < free m i + H m i * y.val + (l.val + 1) * rowLength m i then
        v (ParamIdx.gap y l ⟨d - (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y), by
          have : (l.val + 1) * rowLength m i = l.val * rowLength m i + rowLength m i := by ring
          omega⟩)
      else 0 := by
  set base := free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y
  rw [coeff_X_pow_mul']
  by_cases h : base ≤ d ∧ d < free m i + H m i * y.val + (l.val + 1) * rowLength m i
  · rw [ite_eq_left h.1, dite_eq_left h, finsetSum_coeff]
    have hlt : d - base < rowLength m i - rowTotalLoad m i y := by
      have : (l.val + 1) * rowLength m i = l.val * rowLength m i + rowLength m i := by ring
      omega
    let j0 : Fin (rowLength m i - rowTotalLoad m i y) := ⟨d - base, hlt⟩
    rw [Finset.sum_eq_single j0]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro j _ hne
      rw [coeff_C_mul, coeff_X_pow,
          ite_eq_right (fun heq => hne (Fin.ext heq.symm)), mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [dite_eq_right h]
    by_cases hge : base ≤ d
    · rw [ite_eq_left hge, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right]
      · simp
      · have hj := j.isLt
        have : (l.val + 1) * rowLength m i = l.val * rowLength m i + rowLength m i := by ring
        omega
    · rw [ite_eq_right hge]

/-! ## Section 3B: Setup-Discharged `allReg` Span & `freeSide` / `chainReg` Tangents -/

/-- Closed form `nAt m i (7 + k) = n₇ m i + k * A m i`. -/
lemma jrf_nAt_eq (m : ℕ) (i : Fin 8) (k : ℕ) :
    nAt m i (7 + k) = n₇ m i + k * A m i := by
  induction k with
  | zero => simpa using nAt_seven m i
  | succ k ih =>
    rw [show 7 + (k + 1) = 7 + k + 1 by omega, nAt_succ m i (by omega), ih]
    ring

/-- `nAt m i` is monotone for `7 ≤ a ≤ b`. -/
lemma jrf_nAt_mono (m : ℕ) (i : Fin 8) {a b : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) :
    nAt m i a ≤ nAt m i b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a ≤ b
    · calc nAt m i a ≤ nAt m i b := ih h
        _ ≤ nAt m i b + A m i := Nat.le_add_right _ _
        _ = nAt m i (b + 1) := (nAt_succ m i (by omega)).symm
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

/-- `eAt m i (7 + k) ≥ nAt m i (7 + k + 1)` and `chunkPieceW ≤ jumpGamma`. -/
lemma jrf_jump_ge_nAt_succ {m : ℕ} {i : Fin 8} (h : Setup m i)
    (hact : 2 * capacity m i ≤ actual m i)
    (hspill : 2 * tail m * (3 * m) ≤ minLong m i)
    (k : ℕ) (hk_lo : depth m - 6 - tail m ≤ k) (hk_hi : k < depth m - 6)
    (c : Fin (S m)) :
    nAt m i (7 + k + 1) ≤ jumpGamma m i c ⟨k - (depth m - 6 - tail m), by omega⟩ := by
  have h1 : nAt m i (7 + k + 1) ≤ eAt m i (7 + k) := nAt_succ_le_eAt m i (by omega)
  have h2 : eAt m i (7 + k) = stepWidth (n₇ m i) (A m i) k := by
    rw [eAt_eq m i (by omega)]
    unfold stepWidth
    have hna := jrf_nAt_eq m i k
    have hnb : nAt m i (7 + k + 1) = n₇ m i + (k + 1) * A m i := by
      rw [show 7 + k + 1 = 7 + (k + 1) by omega]; exact jrf_nAt_eq m i (k + 1)
    rw [hna, hnb]; ring
  let step : Fin (tail m) := ⟨k - (depth m - 6 - tail m), by omega⟩
  have h3 : chunkPieceW m i c.val step.succ ≤ jumpGamma m i c step :=
    stepWidth_le_jumpGamma m i h.room hact hspill h.act_pos c step
  have hcw : chunkPieceW m i c.val step.succ = stepWidth (n₇ m i) (A m i) k := by
    unfold chunkPieceW
    have hne : step.succ.val ≠ 0 := Nat.succ_ne_zero _
    rw [ite_eq_right hne]
    congr 1; exact Nat.add_sub_of_le hk_lo
  exact h1.trans (h2.le.trans (hcw.symm.le.trans h3))

/-- Clean `Setup`-packaged version of `allReg_span_at_one`. -/
theorem allReg_span_at_one_of_setup {m : ℕ} {i : Fin 8} (cert : TemplateCert i)
    (h : Setup m i) (hact : 2 * capacity m i ≤ actual m i)
    (hspill : 2 * tail m * (3 * m) ≤ minLong m i)
(hN : cert.spec.N = N i)
    (hN_pos : 0 < cert.spec.N) (hS_pos : 0 < S m) (hdepth_ge : 6 ≤ depth m)
    (y : Fin (U m i) → ℝ) :
    ∃ c : Fin (U m i) → ℝ, ∀ d : Fin (U m i),
      (∑ reg : Fin (U m i), C (c reg) * baseVal (allReg m i cert.spec 0 1 reg.val)).coeff d.val = y d :=
  allReg_span_at_one cert h hN
    (fun k hk_lo hk_hi c => jrf_jump_ge_nAt_succ h hact hspill k hk_lo hk_hi c)
    (fun ha hab _ => jrf_nAt_mono m i ha hab)
    (fun k _ => nAt_succ m i (by omega))
    (nAt_seven m i)
    hN_pos hS_pos hdepth_ge y

/-- Pure `freeRead` tangent vector. -/
def freeReadVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (c : Fin (S m)) (l : Fin (repeats m i)) (coeff : Fin (U m i) → ℝ) :
    Point (ParamIdx m i spec)
  | .freeRead c₀ l₀ reg => if c₀ = c ∧ l₀ = l then coeff reg else 0
  | _ => 0

lemma tangent_freeSide_freeReadVec {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (α β : ℝ) (c₀ c : Fin (S m)) (l₀ l : Fin (repeats m i)) (coeff : Fin (U m i) → ℝ) :
    tangent (freeSide m i spec α β c₀ l₀) (freeReadVec m i spec c l coeff) =
      if c₀ = c ∧ l₀ = l then
        ∑ reg : Fin (U m i), C (coeff reg) * baseVal (allReg m i spec α β reg.val)
      else 0 := by
  unfold freeSide
  rw [tangent_add]
  have hdiag : tangent (∑ j : Fin (U m i / repeats m i + 1),
      if j.val * repeats m i < U m i then
        (MvPolynomial.X (ParamIdx.diagFree c₀ l₀ j) : Param (ParamIdx m i spec)) •
          diagBasis m i spec j.val
      else 0) (freeReadVec m i spec c l coeff) = 0 := by
    rw [jrf_tangent_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · rw [jrf_tangent_smul_X]; simp [freeReadVec]
    · exact jrf_tangent_zero _
  rw [hdiag, add_zero, jrf_tangent_sum]
  by_cases hcl : c₀ = c ∧ l₀ = l
  · rw [ite_eq_left hcl]
    refine Finset.sum_congr rfl fun reg _ => ?_
    rw [jrf_tangent_smul_X]; simp [freeReadVec, hcl]
  · rw [ite_eq_right hcl]
    refine Finset.sum_eq_zero fun reg _ => ?_
    rw [jrf_tangent_smul_X]; simp [freeReadVec, hcl]

/-- Pure `finalRead` tangent vector. -/
def finalReadVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (c : Fin (S m)) (l : Fin (repeats m i)) (coeff : Fin (U m i) → ℝ) :
    Point (ParamIdx m i spec)
  | .finalRead c₀ l₀ reg => if c₀ = c ∧ l₀ = l then coeff reg else 0
  | _ => 0

set_option maxHeartbeats 400000 in
/-- Exact `tangent` expansion of a short-tail step of `chainReg (k + 1) c l`. -/
lemma tangent_chainReg_succ_short {m : ℕ} {i : Fin 8} {spec : TemplateSpec} {α β : ℝ}
    {k : ℕ} (hk : k < depth m - 6) (hshort : depth m - 6 - tail m ≤ k)
    (c : Fin (S m)) (l : Fin (repeats m i))
    {v : Point (ParamIdx m i spec)} (hv : v .eps = 0) :
    let step : Fin (tail m) := ⟨k - (depth m - 6 - tail m), by omega⟩
    let prevReg (r : ℕ) := allReg m i spec α β r
    tangent (chainReg m i spec α β (k + 1) c l) v =
      (X : ℝ[X]) ^ (jumpGamma m i c step) *
        (tangent (chainReg m i spec α β k c l) v +
         tangent ((if k = 0 then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
              (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst'
          else
            ∑ reg : Fin (U m i),
              if reg.val < nAt m i (7 + k) then
                (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
              else 0) +
          diagPiecePoly m i spec c step.castSucc l) v) +
      (C (theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i) +
       C (1 - theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k + 1))) *
        tangent (∑ reg : Fin (U m i),
          if reg.val < nAt m i (7 + k) then
            (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
          else 0) v := by
  intro step prevReg
  have hnotlt : ¬k < depth m - 6 - tail m := by omega
  have hstep_lt : k - (depth m - 6 - tail m) < tail m := by omega
  have hstep_lt' : k - (depth m - 6 - tail m) < tail m + 1 := by omega
  have hlayerA : layerA m i α β k c l.val = (X : ℝ[X]) ^ (jumpGamma m i c step) := by
    unfold layerA; rw [ite_eq_right hnotlt, dite_eq_left hstep_lt]
  have hlayerD : layerD m i α β k c l.val =
      C (theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i) +
      C (1 - theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k + 1)) := by
    unfold layerD; rw [ite_eq_right hnotlt]
  have hprev_eq : ∀ r : ℕ, r < nAt m i (7 + k) →
      (if hr : r < n₇ m i then
        if hM0 : 0 < M₀ m i then
          tmplReg m i spec α β (r / M₀ m i) ⟨r % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
            ⟨(r % M₀ m i) / repeats m i, by
              have : r % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        else 0
      else
        if hA : 0 < A m i then
          let q := (r - n₇ m i) / A m i
          if hq : q < k then
            let rem := (r - n₇ m i) % A m i
            chainReg m i spec α β (q + 1)
              ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                have : rem < S m * repeats m i := Nat.mod_lt _ hA
                rwa [mul_comm])⟩
              ⟨rem % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
          else 0
        else 0) = allReg m i spec α β r := by
    intro r hr
    unfold allReg
    by_cases hr7 : r < n₇ m i
    · simp only [hr7, ↓reduceDIte, ↓reduceIte]
    · simp only [hr7, ↓reduceDIte, ↓reduceIte]
      by_cases hA : 0 < A m i
      · simp only [hA, ↓reduceDIte]
        have hq : (r - n₇ m i) / A m i < k := by
          have hn_eq := jrf_nAt_eq m i k
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        simp only [hq, ↓reduceDIte]
      · simp only [hA, ↓reduceDIte]
  rw [chainReg, dite_eq_left hk]
  rw [tangent_corrected_fixed _ _ _ _ hv, hlayerA, hlayerD]
  rw [ite_eq_right hnotlt, ite_eq_right hnotlt, dite_eq_left hshort, dite_eq_left hstep_lt']
  have htX : tangent ((X : (Param (ParamIdx m i spec))[X]) ^ l.val) v = 0 := by
    have hmap : (X : (Param (ParamIdx m i spec))[X]) ^ l.val =
        ((X : ℝ[X]) ^ l.val).map (MvPolynomial.C : ℝ →+* Param (ParamIdx m i spec)) := by
      rw [Polynomial.map_pow, Polynomial.map_X]
    rw [hmap, tangent_map_C]
  rw [tangent_add, tangent_add, tangent_add, htX, zero_add]
  have hf_eq :
      tangent
        (if k = 0 then
          ∑ l', ∑ inst', ∑ t,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
                (if hr : reg.val < n₇ m i then
                  if hM0 : 0 < M₀ m i then
                    tmplReg m i spec α β (reg.val / M₀ m i)
                      ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                      ⟨(reg.val % M₀ m i) / repeats m i, by
                        have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                  else 0
                else
                  if hA : 0 < A m i then
                    let q := (reg.val - n₇ m i) / A m i
                    if hq : q < k then
                      let rem := (reg.val - n₇ m i) % A m i
                      chainReg m i spec α β (q + 1)
                        ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                          have : rem < S m * repeats m i := Nat.mod_lt _ hA
                          rwa [mul_comm])⟩
                        ⟨rem % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                    else 0
                  else 0)
            else 0) v =
      tangent
        (if k = 0 then
          ∑ l', ∑ inst', ∑ t,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
            else 0) v := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      congr 1; refine Finset.sum_congr rfl fun reg _ => ?_
      by_cases hreg : reg.val < nAt m i (7 + k)
      · simp only [hreg, ↓reduceIte]; exact congrArg _ (hprev_eq reg.val hreg)
      · simp only [hreg, ↓reduceIte]
  have hg_eq :
      tangent (∑ reg : Fin (U m i),
        if reg.val < nAt m i (7 + k) then
          (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
            (if hr : reg.val < n₇ m i then
              if hM0 : 0 < M₀ m i then
                tmplReg m i spec α β (reg.val / M₀ m i)
                  ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                  ⟨(reg.val % M₀ m i) / repeats m i, by
                    have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
              else 0
            else
              if hA : 0 < A m i then
                let q := (reg.val - n₇ m i) / A m i
                if hq : q < k then
                  let rem := (reg.val - n₇ m i) % A m i
                  chainReg m i spec α β (q + 1)
                    ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                      have : rem < S m * repeats m i := Nat.mod_lt _ hA
                      rwa [mul_comm])⟩
                    ⟨rem % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                else 0
              else 0)
        else 0) v =
      tangent (∑ reg : Fin (U m i),
        if reg.val < nAt m i (7 + k) then
          (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
        else 0) v := by
    congr 1; refine Finset.sum_congr rfl fun reg _ => ?_
    by_cases hreg : reg.val < nAt m i (7 + k)
    · simp only [hreg, ↓reduceIte]; exact congrArg _ (hprev_eq reg.val hreg)
    · simp only [hreg, ↓reduceIte]
  rw [hf_eq, hg_eq, tangent_add]
  rfl

/-! ## Section 3C: Isolated Parameter Vectors for `layerF`, `layerG`, `diagFree`, `diagPiece` -/

/-- Pure `diagFree` tangent vector on a single `(c, l)`. -/
def diagFreeVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (c : Fin (S m)) (l : Fin (repeats m i))
    (coeff : Fin (U m i / repeats m i + 1) → ℝ) :
    Point (ParamIdx m i spec)
  | .diagFree c₀ l₀ j => if c₀ = c ∧ l₀ = l then coeff j else 0
  | _ => 0

/-- Pure `diagPiece` tangent vector on a single `(c, step, l)`. -/
def diagPieceVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (c : Fin (S m)) (step : Fin (tail m + 1)) (l : Fin (repeats m i))
    (coeff : Fin (W m i / repeats m i + 1) → ℝ) :
    Point (ParamIdx m i spec)
  | .diagPiece c₀ s₀ l₀ j => if c₀ = c ∧ s₀ = step ∧ l₀ = l then coeff j else 0
  | _ => 0

/-- Pure `layerF` tangent vector on a single `(k, c, l)`. -/
def layerFVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (k : Fin (depth m - 6)) (c : Fin (S m)) (l : Fin (repeats m i))
    (coeff : Fin (U m i) → ℝ) :
    Point (ParamIdx m i spec)
  | .layerF k₀ c₀ l₀ reg => if k₀ = k ∧ c₀ = c ∧ l₀ = l then coeff reg else 0
  | _ => 0

/-- Pure `layerG` tangent vector on a single `(k, c, l)`. -/
def layerGVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (k : Fin (depth m - 6)) (c : Fin (S m)) (l : Fin (repeats m i))
    (coeff : Fin (U m i) → ℝ) :
    Point (ParamIdx m i spec)
  | .layerG k₀ c₀ l₀ reg => if k₀ = k ∧ c₀ = c ∧ l₀ = l then coeff reg else 0
  | _ => 0

lemma tangent_freeSide_diagFreeVec {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hM : 0 < repeats m i) (α β : ℝ)
    (c₀ c : Fin (S m)) (l₀ l : Fin (repeats m i))
    (coeff : Fin (U m i / repeats m i + 1) → ℝ)
    (d : ℕ) (hd : d < U m i) :
    (tangent (freeSide m i spec α β c₀ l₀) (diagFreeVec m i spec c l coeff)).coeff d =
      if c₀ = c ∧ l₀ = l then
        coeff ⟨d / repeats m i, Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hd))⟩
      else 0 := by
  unfold freeSide
  rw [tangent_add]
  have hread : tangent (∑ reg : Fin (U m i),
      (MvPolynomial.X (ParamIdx.freeRead c₀ l₀ reg) : Param (ParamIdx m i spec)) •
        allReg m i spec α β reg.val) (diagFreeVec m i spec c l coeff) = 0 := by
    rw [jrf_tangent_sum]
    exact Finset.sum_eq_zero fun reg _ => by rw [jrf_tangent_smul_X]; simp [diagFreeVec]
  rw [hread, zero_add, coeff_tangent_diagFree hM c₀ l₀ _ d hd]
  simp [diagFreeVec]

private lemma jrf_tangent_fixed_mul {σ : Type*} [Fintype σ] (P : ℝ[X]) (Q : (Param σ)[X])
    (v : Point σ) :
    tangent (P.map (MvPolynomial.C : ℝ →+* Param σ) * Q) v = P * tangent Q v := by
  rw [tangent_mul, baseVal_map_C, tangent_map_C, mul_zero, add_zero]

lemma tangent_chainReg_base_zero {m : ℕ} {i : Fin 8} {spec : TemplateSpec} {α β : ℝ}
    {v : Point (ParamIdx m i spec)}
    (htmpl1 : ∀ l₁ i₁ k l₂ i₂ t, v (.tmpl1 l₁ i₁ k l₂ i₂ t) = 0)
    (htmpl2 : ∀ l₁ i₁ k l₂ i₂ t, v (.tmpl2 l₁ i₁ k l₂ i₂ t) = 0)
    (heps : v .eps = 0) (idx : ℕ) (hidx : idx < spec.N) (hwf : specWellFormed spec)
    (l : Fin (repeats m i)) (inst : Fin (J m i)) :
    tangent (tmplReg m i spec α β idx l inst) v = 0 := by
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    unfold tmplReg
    by_cases hw0 : idx < spec.w 0
    · simp only [hw0, ↓reduceIte]
      have hmap : (X : (Param (ParamIdx m i spec))[X]) ^ (l.val + inst.val * repeats m i + idx * M₀ m i) =
          ((X : ℝ[X]) ^ (l.val + inst.val * repeats m i + idx * M₀ m i)).map MvPolynomial.C := by
        rw [Polynomial.map_pow, Polynomial.map_X]
      rw [hmap, tangent_map_C]
    · simp only [hw0, ↓reduceIte]
      have hk : idx - spec.w 0 < spec.srcGates.size := by have := hwf.1; omega
      simp only [hk, ↓reduceDIte]
      set k := idx - spec.w 0
      set sg := spec.srcGates[k]
      rw [tangent_corrected_fixed _ _ _ _ heps]
      have hF : tangent
          ((∑ t ∈ Finset.range sg.nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * ((sg.a1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           ∑ t : Fin spec.N,
              if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
                ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l' inst'
              else 0) v = 0 := by
        rw [tangent_add, tangent_add, jrf_tangent_sum, jrf_tangent_sum, jrf_tangent_sum]
        have h1 : ∑ t ∈ Finset.range sg.nPrev, tangent (if ht : t < idx then
            C (MvPolynomial.C (theta α β l.val * ((sg.a1.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst else 0) v = 0 :=
          Finset.sum_eq_zero fun t _ => by
            split_ifs with ht
            · have hC : C (MvPolynomial.C (theta α β l.val * ((sg.a1.getD t 0 : ℕ) : ℝ))) =
                  (C (theta α β l.val * ((sg.a1.getD t 0 : ℕ) : ℝ))).map (MvPolynomial.C : ℝ →+* Param (ParamIdx m i spec)) := by
                simp [Polynomial.map_C]
              rw [hC, jrf_tangent_fixed_mul, ih t ht (lt_trans ht hidx), mul_zero]
            · exact jrf_tangent_zero v
        have h2 : ∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
            tangent (if ht : t < idx then
              C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))) *
                tmplReg m i spec α β t l inst else 0) v = 0 :=
          Finset.sum_eq_zero fun t _ => by
            split_ifs with ht
            · have hC : C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))) =
                  (C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))).map (MvPolynomial.C : ℝ →+* Param (ParamIdx m i spec)) := by
                simp [Polynomial.map_C]
              rw [hC, jrf_tangent_fixed_mul, ih t ht (lt_trans ht hidx), mul_zero]
            · exact jrf_tangent_zero v
        have h3 : ∑ t : Fin spec.N, tangent (if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
              (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst' else 0) v = 0 :=
          Finset.sum_eq_zero fun t _ => by
            split_ifs
            · rw [jrf_tangent_sum]
              refine Finset.sum_eq_zero fun l' _ => ?_
              rw [jrf_tangent_sum]
              exact Finset.sum_eq_zero fun inst' _ => by rw [jrf_tangent_smul_X, htmpl1]; simp
            · exact jrf_tangent_zero v
        rw [h1, h2, h3, add_zero, add_zero]
      have hG : tangent
          ((∑ t ∈ Finset.range sg.nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * ((sg.a2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           ∑ t : Fin spec.N,
              if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
                ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l' inst'
              else 0) v = 0 := by
        rw [tangent_add, tangent_add, jrf_tangent_sum, jrf_tangent_sum, jrf_tangent_sum]
        have h1 : ∑ t ∈ Finset.range sg.nPrev, tangent (if ht : t < idx then
            C (MvPolynomial.C (theta α β l.val * ((sg.a2.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst else 0) v = 0 :=
          Finset.sum_eq_zero fun t _ => by
            split_ifs with ht
            · have hC : C (MvPolynomial.C (theta α β l.val * ((sg.a2.getD t 0 : ℕ) : ℝ))) =
                  (C (theta α β l.val * ((sg.a2.getD t 0 : ℕ) : ℝ))).map (MvPolynomial.C : ℝ →+* Param (ParamIdx m i spec)) := by
                simp [Polynomial.map_C]
              rw [hC, jrf_tangent_fixed_mul, ih t ht (lt_trans ht hidx), mul_zero]
            · exact jrf_tangent_zero v
        have h2 : ∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
            tangent (if ht : t < idx then
              C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))) *
                tmplReg m i spec α β t l inst else 0) v = 0 :=
          Finset.sum_eq_zero fun t _ => by
            split_ifs with ht
            · have hC : C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))) =
                  (C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))).map (MvPolynomial.C : ℝ →+* Param (ParamIdx m i spec)) := by
                simp [Polynomial.map_C]
              rw [hC, jrf_tangent_fixed_mul, ih t ht (lt_trans ht hidx), mul_zero]
            · exact jrf_tangent_zero v
        have h3 : ∑ t : Fin spec.N, tangent (if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
              (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst' else 0) v = 0 :=
          Finset.sum_eq_zero fun t _ => by
            split_ifs
            · rw [jrf_tangent_sum]
              refine Finset.sum_eq_zero fun l' _ => ?_
              rw [jrf_tangent_sum]
              exact Finset.sum_eq_zero fun inst' _ => by rw [jrf_tangent_smul_X, htmpl2]; simp
            · exact jrf_tangent_zero v
        rw [h1, h2, h3, add_zero, add_zero]
      rw [hF, hG, mul_zero, mul_zero, add_zero]

/-! ## Section 3D: Exact Step-Level Isolation & Short-Tail Propagation -/

set_option maxHeartbeats 400000 in
/-- Exact `tangent` expansion of a long layer `k < depth m - 6 - tail m`. -/
lemma tangent_chainReg_succ_long {m : ℕ} {i : Fin 8} {spec : TemplateSpec} {α β : ℝ}
    {k : ℕ} (hk : k < depth m - 6) (hlong : k < depth m - 6 - tail m)
    (c : Fin (S m)) (l : Fin (repeats m i))
    {v : Point (ParamIdx m i spec)} (hv : v .eps = 0) :
    let prevReg (r : ℕ) := allReg m i spec α β r
    tangent (chainReg m i spec α β (k + 1) c l) v =
      (C (theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i) +
       C (1 - theta α β l.val) * (X : ℝ[X]) ^ (eAt m i (7 + k))) *
        (C (1 - theta α β l.val) * tangent (chainReg m i spec α β k c l) v +
         tangent (if k = 0 then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
              (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst'
          else
            ∑ reg : Fin (U m i),
              if reg.val < nAt m i (7 + k) then
                (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
              else 0) v) +
      (C (1 - theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k + 1))) *
        tangent (∑ reg : Fin (U m i),
          if reg.val < nAt m i (7 + k) then
            (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
          else 0) v := by
  intro prevReg
  have hnotshort : ¬(depth m - 6 - tail m ≤ k) := by omega
  have hlayerA : layerA m i α β k c l.val =
      C (theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i) +
      C (1 - theta α β l.val) * (X : ℝ[X]) ^ (eAt m i (7 + k)) := by
    unfold layerA; rw [ite_eq_left hlong]
  have hlayerD : layerD m i α β k c l.val =
      C (1 - theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k + 1)) := by
    unfold layerD; rw [ite_eq_left hlong]
  have hprev_eq : ∀ r : ℕ, r < nAt m i (7 + k) →
      (if hr : r < n₇ m i then
        if hM0 : 0 < M₀ m i then
          tmplReg m i spec α β (r / M₀ m i) ⟨r % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
            ⟨(r % M₀ m i) / repeats m i, by
              have : r % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        else 0
      else
        if hA : 0 < A m i then
          let q := (r - n₇ m i) / A m i
          if hq : q < k then
            let rem := (r - n₇ m i) % A m i
            chainReg m i spec α β (q + 1)
              ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                have : rem < S m * repeats m i := Nat.mod_lt _ hA
                rwa [mul_comm])⟩
              ⟨rem % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
          else 0
        else 0) = allReg m i spec α β r := by
    intro r hr
    unfold allReg
    by_cases hr7 : r < n₇ m i
    · simp only [hr7, ↓reduceDIte, ↓reduceIte]
    · simp only [hr7, ↓reduceDIte, ↓reduceIte]
      by_cases hA : 0 < A m i
      · simp only [hA, ↓reduceDIte]
        have hq : (r - n₇ m i) / A m i < k := by
          have hn_eq := jrf_nAt_eq m i k
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        simp only [hq, ↓reduceDIte]
      · simp only [hA, ↓reduceDIte]
  rw [chainReg, dite_eq_left hk]
  rw [tangent_corrected_fixed _ _ _ _ hv, hlayerA, hlayerD]
  rw [ite_eq_left hlong, ite_eq_left hlong, dite_eq_right hnotshort]
  have htX : tangent (C (MvPolynomial.C (theta α β l.val)) *
      (X : (Param (ParamIdx m i spec))[X]) ^ l.val) v = 0 := by
    have hmap : C (MvPolynomial.C (theta α β l.val)) *
        (X : (Param (ParamIdx m i spec))[X]) ^ l.val =
        (C (theta α β l.val) * (X : ℝ[X]) ^ l.val).map
          (MvPolynomial.C : ℝ →+* Param (ParamIdx m i spec)) := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rw [hmap, tangent_map_C]
  have htY : tangent (C (MvPolynomial.C (1 - theta α β l.val)) *
      chainReg m i spec α β k c l) v =
      C (1 - theta α β l.val) * tangent (chainReg m i spec α β k c l) v := by
    have hC : C (MvPolynomial.C (1 - theta α β l.val)) =
        (C (1 - theta α β l.val)).map (MvPolynomial.C : ℝ →+* Param (ParamIdx m i spec)) := by
      simp [Polynomial.map_C]
    rw [hC, jrf_tangent_fixed_mul]
  rw [add_zero, tangent_add, tangent_add, htX, zero_add, htY]
  have hf_eq :
      tangent
        (if k = 0 then
          ∑ l', ∑ inst', ∑ t,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
                (if hr : reg.val < n₇ m i then
                  if hM0 : 0 < M₀ m i then
                    tmplReg m i spec α β (reg.val / M₀ m i)
                      ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                      ⟨(reg.val % M₀ m i) / repeats m i, by
                        have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                  else 0
                else
                  if hA : 0 < A m i then
                    let q := (reg.val - n₇ m i) / A m i
                    if hq : q < k then
                      let rem := (reg.val - n₇ m i) % A m i
                      chainReg m i spec α β (q + 1)
                        ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                          have : rem < S m * repeats m i := Nat.mod_lt _ hA
                          rwa [mul_comm])⟩
                        ⟨rem % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                    else 0
                  else 0)
            else 0) v =
      tangent
        (if k = 0 then
          ∑ l', ∑ inst', ∑ t,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
            else 0) v := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      congr 1; refine Finset.sum_congr rfl fun reg _ => ?_
      by_cases hreg : reg.val < nAt m i (7 + k)
      · simp only [hreg, ↓reduceIte]; exact congrArg _ (hprev_eq reg.val hreg)
      · simp only [hreg, ↓reduceIte]
  have hg_eq :
      tangent (∑ reg : Fin (U m i),
        if reg.val < nAt m i (7 + k) then
          (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
            (if hr : reg.val < n₇ m i then
              if hM0 : 0 < M₀ m i then
                tmplReg m i spec α β (reg.val / M₀ m i)
                  ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                  ⟨(reg.val % M₀ m i) / repeats m i, by
                    have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
              else 0
            else
              if hA : 0 < A m i then
                let q := (reg.val - n₇ m i) / A m i
                if hq : q < k then
                  let rem := (reg.val - n₇ m i) % A m i
                  chainReg m i spec α β (q + 1)
                    ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                      have : rem < S m * repeats m i := Nat.mod_lt _ hA
                      rwa [mul_comm])⟩
                    ⟨rem % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                else 0
              else 0)
        else 0) v =
      tangent (∑ reg : Fin (U m i),
        if reg.val < nAt m i (7 + k) then
          (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
        else 0) v := by
    congr 1; refine Finset.sum_congr rfl fun reg _ => ?_
    by_cases hreg : reg.val < nAt m i (7 + k)
    · simp only [hreg, ↓reduceIte]; exact congrArg _ (hprev_eq reg.val hreg)
    · simp only [hreg, ↓reduceIte]
  rw [hf_eq, hg_eq]

/-- Any tangent vector that vanishes on all template parameters, `layerF`, `layerG`,
and `diagPiece` parameters up to layer `k` has zero tangent on `chainReg k c l`. -/
lemma tangent_chainReg_zero_of_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec} {α β : ℝ}
    (hwf : specWellFormed spec) {v : Point (ParamIdx m i spec)}
    (heps : v .eps = 0)
    (htmpl1 : ∀ l₁ i₁ k₀ l₂ i₂ t, v (.tmpl1 l₁ i₁ k₀ l₂ i₂ t) = 0)
    (htmpl2 : ∀ l₁ i₁ k₀ l₂ i₂ t, v (.tmpl2 l₁ i₁ k₀ l₂ i₂ t) = 0)
    (htmplR : ∀ c₀ l₀ l₁ i₁ t, v (.tmplRead c₀ l₀ l₁ i₁ t) = 0)
    (k : ℕ) (hk_le : k ≤ depth m - 6)
    (hF : ∀ (k₀ : Fin (depth m - 6)), k₀.val < k → ∀ c₀ l₀ reg, v (.layerF k₀ c₀ l₀ reg) = 0)
    (hG : ∀ (k₀ : Fin (depth m - 6)), k₀.val < k → ∀ c₀ l₀ reg, v (.layerG k₀ c₀ l₀ reg) = 0)
    (hD : ∀ (s₀ : Fin (tail m + 1)), depth m - 6 - tail m + s₀.val < k → ∀ c₀ l₀ j, v (.diagPiece c₀ s₀ l₀ j) = 0)
    (c : Fin (S m)) (l : Fin (repeats m i)) :
    tangent (chainReg m i spec α β k c l) v = 0 := by
  induction k generalizing c l with
  | zero =>
    unfold chainReg
    split_ifs with hc
    · exact tangent_chainReg_base_zero htmpl1 htmpl2 heps _ (by
        have hJ : 0 < J m i := by
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hc
        exact hwf.2.2.2.2 (c.val / J m i) (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))) hwf l _
    · exact jrf_tangent_zero v
  | succ k ih =>
    have hk : k < depth m - 6 := by omega
    have hprev := ih (by omega)
      (fun k₀ hk₀ => hF k₀ (by omega))
      (fun k₀ hk₀ => hG k₀ (by omega))
      (fun s₀ hs₀ => hD s₀ (by omega)) c l
    have hft : tangent (if k = 0 then
        ∑ l', ∑ inst', ∑ t,
          (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
            tmplReg m i spec α β t.val l' inst'
      else
        ∑ reg : Fin (U m i),
          if reg.val < nAt m i (7 + k) then
            (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
              allReg m i spec α β reg.val
          else 0) v = 0 := by
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        simp_rw [jrf_tangent_sum]
        exact Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun inst' _ =>
          Finset.sum_eq_zero fun t _ => by rw [jrf_tangent_smul_X, htmplR]; simp
      · simp only [hk0, ↓reduceIte, jrf_tangent_sum]
        exact Finset.sum_eq_zero fun reg _ => by
          split_ifs
          · rw [jrf_tangent_smul_X, hF ⟨k, hk⟩ (Nat.lt_succ_self k)]; simp
          · exact jrf_tangent_zero v
    have hgt : tangent (∑ reg : Fin (U m i),
        if reg.val < nAt m i (7 + k) then
          (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
            allReg m i spec α β reg.val
        else 0) v = 0 := by
      rw [jrf_tangent_sum]
      exact Finset.sum_eq_zero fun reg _ => by
        split_ifs
        · rw [jrf_tangent_smul_X, hG ⟨k, hk⟩ (Nat.lt_succ_self k)]; simp
        · exact jrf_tangent_zero v
    by_cases hlong : k < depth m - 6 - tail m
    · rw [tangent_chainReg_succ_long hk hlong c l heps, hprev, hft, hgt]; simp
    · have hshort : depth m - 6 - tail m ≤ k := by omega
      rw [tangent_chainReg_succ_short hk hshort c l heps, hprev, tangent_add, hft, hgt]
      have hdt : tangent (diagPiecePoly m i spec c (Fin.castSucc ⟨k - (depth m - 6 - tail m), by omega⟩) l) v = 0 := by
        unfold diagPiecePoly; rw [jrf_tangent_sum]
        exact Finset.sum_eq_zero fun j _ => by
          split_ifs
          · rw [jrf_tangent_smul_X, hD (Fin.castSucc ⟨k - (depth m - 6 - tail m), by omega⟩) (by dsimp; omega)]; simp
          · exact jrf_tangent_zero v
      rw [hdt]; simp

/-! ## Section 3E: `finalSide` Isolation & Short-Tail Jump Propagation -/

lemma tangent_finalSide_finalReadVec {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hwf : specWellFormed spec) (α β : ℝ)
    (c₀ c : Fin (S m)) (l₀ l : Fin (repeats m i)) (coeff : Fin (U m i) → ℝ) :
    tangent (finalSide m i spec α β c₀ l₀) (finalReadVec m i spec c l coeff) =
      if c₀ = c ∧ l₀ = l then
        ∑ reg : Fin (U m i), C (coeff reg) * baseVal (allReg m i spec α β reg.val)
      else 0 := by
  unfold finalSide
  rw [tangent_add, tangent_add]
  have hchain : tangent (chainReg m i spec α β (depth m - 6) c₀ l₀)
      (finalReadVec m i spec c l coeff) = 0 :=
    tangent_chainReg_zero_of_lt hwf rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (depth m - 6) le_rfl
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) c₀ l₀
  have hdiag : tangent (diagPiecePoly m i spec c₀ (Fin.last (tail m)) l₀)
      (finalReadVec m i spec c l coeff) = 0 := by
    unfold diagPiecePoly; rw [jrf_tangent_sum]
    exact Finset.sum_eq_zero fun j _ => by
      split_ifs
      · rw [jrf_tangent_smul_X]; simp [finalReadVec]
      · exact jrf_tangent_zero _
  rw [hchain, hdiag, zero_add, add_zero, jrf_tangent_sum]
  by_cases hcl : c₀ = c ∧ l₀ = l
  · rw [ite_eq_left hcl]
    refine Finset.sum_congr rfl fun reg _ => ?_
    rw [jrf_tangent_smul_X]; simp [finalReadVec, hcl]
  · rw [ite_eq_right hcl]
    refine Finset.sum_eq_zero fun reg _ => ?_
    rw [jrf_tangent_smul_X]; simp [finalReadVec, hcl]

/-- Pure `diagPiece` on `Fin.last (tail m)` hits only `finalSide c l`. -/
lemma tangent_finalSide_diagPieceLast {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hM : 0 < repeats m i) (hwf : specWellFormed spec) (α β : ℝ)
    (c₀ c : Fin (S m)) (l₀ l : Fin (repeats m i))
    (hw : chunkPieceW m i c₀.val (Fin.last (tail m)) ≤ W m i)
    (coeff : Fin (W m i / repeats m i + 1) → ℝ)
    (d : ℕ) (hd : d < chunkPieceW m i c₀.val (Fin.last (tail m))) :
    (tangent (finalSide m i spec α β c₀ l₀)
      (diagPieceVec m i spec c (Fin.last (tail m)) l coeff)).coeff d =
      if c₀ = c ∧ l₀ = l then
        coeff ⟨d / repeats m i,
          Nat.lt_succ_of_le (Nat.div_le_div_right (le_trans (le_of_lt hd) hw))⟩
      else 0 := by
  unfold finalSide
  rw [tangent_add, tangent_add]
  have hchain : tangent (chainReg m i spec α β (depth m - 6) c₀ l₀)
      (diagPieceVec m i spec c (Fin.last (tail m)) l coeff) = 0 :=
    tangent_chainReg_zero_of_lt hwf rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (depth m - 6) le_rfl
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun s₀ hs₀ c₁ l₁ j => by
        have hsne : s₀ ≠ Fin.last (tail m) := by
          intro heq; subst heq; dsimp at hs₀; omega
        simp [diagPieceVec, hsne]) c₀ l₀
  have hread : tangent (∑ reg : Fin (U m i),
      (MvPolynomial.X (ParamIdx.finalRead c₀ l₀ reg) : Param (ParamIdx m i spec)) •
        allReg m i spec α β reg.val)
      (diagPieceVec m i spec c (Fin.last (tail m)) l coeff) = 0 := by
    rw [jrf_tangent_sum]
    exact Finset.sum_eq_zero fun reg _ => by rw [jrf_tangent_smul_X]; simp [diagPieceVec]
  rw [hchain, hread, zero_add, zero_add, coeff_tangent_diagPiecePoly hM c₀ (Fin.last (tail m)) hw l₀ _ d hd]
  simp [diagPieceVec]

/-- Short-tail propagation: if a tangent vector `v` vanishes on all `layerF`, `layerG`,
and `diagPiece` parameters in layers `[k₁, k₂)` (inside the short tail), then
`tangent (chainReg k₂ c l) v = X^(∑ jumpGamma) * tangent (chainReg k₁ c l) v`. -/
lemma tangent_chainReg_propagate_short {m : ℕ} {i : Fin 8} {spec : TemplateSpec} {α β : ℝ}
    {v : Point (ParamIdx m i spec)} (heps : v .eps = 0)
    (c : Fin (S m)) (l : Fin (repeats m i))
    {k₁ k₂ : ℕ} (hk₁ : depth m - 6 - tail m ≤ k₁) (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ depth m - 6)
    (hF : ∀ (k₀ : Fin (depth m - 6)), k₁ ≤ k₀.val → k₀.val < k₂ → ∀ reg, v (.layerF k₀ c l reg) = 0)
    (hG : ∀ (k₀ : Fin (depth m - 6)), k₁ ≤ k₀.val → k₀.val < k₂ → ∀ reg, v (.layerG k₀ c l reg) = 0)
    (hTmplR : k₁ = 0 → k₁ < k₂ → ∀ l' inst' t, v (.tmplRead c l l' inst' t) = 0)
    (hD : ∀ (s₀ : Fin (tail m)), k₁ ≤ depth m - 6 - tail m + s₀.val →
        depth m - 6 - tail m + s₀.val < k₂ → ∀ j, v (.diagPiece c s₀.castSucc l j) = 0) :
    tangent (chainReg m i spec α β k₂ c l) v =
      (X : ℝ[X]) ^ (∑ j ∈ Finset.Ico k₁ k₂,
        if hj : depth m - 6 - tail m ≤ j ∧ j < depth m - 6 then
          jumpGamma m i c ⟨j - (depth m - 6 - tail m), by omega⟩
        else 0) *
        tangent (chainReg m i spec α β k₁ c l) v := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; simp
  | succ k ih =>
    by_cases hle : k₁ ≤ k
    · have hprev := ih hle (by omega)
        (fun k₀ hlo hhi => hF k₀ hlo (by omega))
        (fun k₀ hlo hhi => hG k₀ hlo (by omega))
        (fun hk0 _ => hTmplR hk0 (by omega))
        (fun s₀ hlo hhi => hD s₀ hlo (by omega))
      have hk_lt : k < depth m - 6 := by omega
      have hshort : depth m - 6 - tail m ≤ k := by omega
      rw [tangent_chainReg_succ_short hk_lt hshort c l heps]
      have hft : tangent (if k = 0 then
          ∑ l', ∑ inst', ∑ t,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk_lt⟩ c l reg) : Param (ParamIdx m i spec)) •
                allReg m i spec α β reg.val
            else 0) v = 0 := by
        by_cases hk0 : k = 0
        · have hk10 : k₁ = 0 := by omega
          simp only [hk0, ↓reduceIte]
          simp_rw [jrf_tangent_sum]
          exact Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun inst' _ =>
            Finset.sum_eq_zero fun t _ => by rw [jrf_tangent_smul_X, hTmplR hk10 (by omega)]; simp
        · simp only [hk0, ↓reduceIte, jrf_tangent_sum]
          exact Finset.sum_eq_zero fun reg _ => by
            split_ifs
            · rw [jrf_tangent_smul_X, hF ⟨k, hk_lt⟩ hle (Nat.lt_succ_self k)]; simp
            · exact jrf_tangent_zero v
      have hdt : tangent (diagPiecePoly m i spec c
          (Fin.castSucc ⟨k - (depth m - 6 - tail m), by omega⟩) l) v = 0 := by
        unfold diagPiecePoly; rw [jrf_tangent_sum]
        exact Finset.sum_eq_zero fun j _ => by
          split_ifs
          · rw [jrf_tangent_smul_X, hD ⟨k - (depth m - 6 - tail m), by omega⟩
              (by dsimp; omega) (by dsimp; omega)]; simp
          · exact jrf_tangent_zero v
      have hgt : tangent (∑ reg : Fin (U m i),
          if reg.val < nAt m i (7 + k) then
            (MvPolynomial.X (ParamIdx.layerG ⟨k, hk_lt⟩ c l reg) : Param (ParamIdx m i spec)) •
              allReg m i spec α β reg.val
          else 0) v = 0 := by
        rw [jrf_tangent_sum]
        exact Finset.sum_eq_zero fun reg _ => by
          split_ifs
          · rw [jrf_tangent_smul_X, hG ⟨k, hk_lt⟩ hle (Nat.lt_succ_self k)]; simp
          · exact jrf_tangent_zero v
      rw [tangent_add, hft, hdt, hgt, add_zero, add_zero, mul_zero, add_zero, hprev]
      rw [Finset.sum_Ico_succ_top hle, dite_eq_left ⟨hshort, hk_lt⟩, pow_add]
      ring
    · have : k₁ = k + 1 := by omega
      subst this; simp

/-! ## Section 3F: `jumpGamma` Telescoping & Exact Shifted Piece Isolation -/

/-- `zStart` difference is independent of copy index `l`. -/
lemma zStart_sub_eq_zero (m : ℕ) (i : Fin 8) (c : Fin (S m))
    (s₁ s₂ : Fin (tail m + 1)) (l : ℕ) :
    zStart m i c s₁ l - zStart m i c s₂ l = zStart m i c s₁ 0 - zStart m i c s₂ 0 := by
  unfold zStart; omega

/-- Telescoping sum of `jumpGamma` from `step` to `Fin.last (tail m)` equals
`zStart c step l - zStart c (Fin.last tail) l`. -/
lemma sum_jumpGamma_eq_zStart_sub (m : ℕ) (i : Fin 8) (c : Fin (S m)) (l : ℕ)
    (htail : tail m ≤ depth m - 6)
    (hmono : ∀ s : Fin (tail m), zStart m i c s.succ 0 ≤ zStart m i c s.castSucc 0)
    (step : Fin (tail m + 1)) :
    (∑ j ∈ Finset.Ico (depth m - 6 - tail m + step.val) (depth m - 6),
      if hj : depth m - 6 - tail m ≤ j ∧ j < depth m - 6 then
        jumpGamma m i c ⟨j - (depth m - 6 - tail m), by omega⟩
      else 0) =
    zStart m i c step l - zStart m i c (Fin.last (tail m)) l := by
  rw [zStart_sub_eq_zero]
  set base := depth m - 6 - tail m
  have hbase : base + tail m = depth m - 6 := by omega
  have haux : ∀ d : ℕ, d ≤ tail m →
      (∑ j ∈ Finset.Ico (base + (tail m - d)) (base + tail m),
        if hj : base ≤ j ∧ j < depth m - 6 then
          jumpGamma m i c ⟨j - base, by omega⟩
        else 0) =
      zStart m i c ⟨tail m - d, by omega⟩ 0 - zStart m i c (Fin.last (tail m)) 0 := by
    intro d hd
    induction d with
    | zero => simp [Fin.last]
    | succ d ih =>
      have hlt : base + (tail m - (d + 1)) < base + (tail m - d) := by omega
      have hpos : base + (tail m - (d + 1)) < base + tail m := by omega
      have hcons : Finset.Ico (base + (tail m - (d + 1))) (base + tail m) =
          insert (base + (tail m - (d + 1))) (Finset.Ico (base + (tail m - d)) (base + tail m)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : base + (tail m - (d + 1)) ∉ Finset.Ico (base + (tail m - d)) (base + tail m) := by
        simp only [Finset.mem_Ico]; omega
      rw [hcons, Finset.sum_insert hnotmem, ih (by omega)]
      have hcond : base ≤ base + (tail m - (d + 1)) ∧ base + (tail m - (d + 1)) < depth m - 6 := by omega
      rw [dite_eq_left hcond]
      let s0 : Fin (tail m) := ⟨tail m - (d + 1), by omega⟩
      have hs0_eq : (⟨base + (tail m - (d + 1)) - base, by omega⟩ : Fin (tail m)) = s0 :=
        Fin.ext (by dsimp [s0]; omega)
      rw [hs0_eq]
      have hs0_succ : s0.succ = (⟨tail m - d, by omega⟩ : Fin (tail m + 1)) :=
        Fin.ext (by dsimp [s0]; omega)
      have hs0_cast : s0.castSucc = (⟨tail m - (d + 1), by omega⟩ : Fin (tail m + 1)) :=
        Fin.ext (by dsimp [s0])
      unfold jumpGamma
      rw [hs0_succ, hs0_cast]
      have hm1 : zStart m i c ⟨tail m - d, by omega⟩ 0 ≤ zStart m i c ⟨tail m - (d + 1), by omega⟩ 0 := by
        have := hmono s0; rwa [hs0_succ, hs0_cast] at this
      have hm2 : ∀ t : ℕ, (ht : t ≤ tail m) →
          zStart m i c (Fin.last (tail m)) 0 ≤ zStart m i c ⟨t, by omega⟩ 0 := by
        intro t ht
        induction t_diff : tail m - t generalizing t with
        | zero =>
          have : t = tail m := by omega
          subst this; exact le_rfl
        | succ k ihk =>
          have hst : t < tail m := by omega
          let st : Fin (tail m) := ⟨t, hst⟩
          have hle1 : zStart m i c ⟨t + 1, by omega⟩ 0 ≤ zStart m i c ⟨t, by omega⟩ 0 := hmono st
          have hle2 := ihk (t + 1) (by omega) (by omega)
          exact le_trans hle2 hle1
      have hlast_le := hm2 (tail m - d) (by omega)
      omega
  have := haux (tail m - step.val) (by omega)
  have hsub_eq : tail m - (tail m - step.val) = step.val := by omega
  have hfin : (⟨tail m - (tail m - step.val), by omega⟩ : Fin (tail m + 1)) = step := Fin.ext hsub_eq
  rw [hfin, hbase] at this
  rwa [hsub_eq] at this

/-- Pure `diagPiece` on a short step `step : Fin (tail m)` propagates cleanly through
`finalSide c l` with exact shift `X ^ (zStart c step l - zStart c (Fin.last tail) l)`. -/
lemma tangent_finalSide_diagPieceShort {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hwf : specWellFormed spec) (α β : ℝ)
    (htail : tail m ≤ depth m - 6)
    (hmono : ∀ (c : Fin (S m)) (s : Fin (tail m)),
      zStart m i c s.succ 0 ≤ zStart m i c s.castSucc 0)
    (c₀ c : Fin (S m)) (step : Fin (tail m)) (l₀ l : Fin (repeats m i))
    (coeff : Fin (W m i / repeats m i + 1) → ℝ) :
    tangent (finalSide m i spec α β c₀ l₀) (diagPieceVec m i spec c step.castSucc l coeff) =
      if c₀ = c ∧ l₀ = l then
        (X : ℝ[X]) ^ (zStart m i c step.castSucc l.val - zStart m i c (Fin.last (tail m)) l.val) *
          tangent (diagPiecePoly m i spec c step.castSucc l)
            (diagPieceVec m i spec c step.castSucc l coeff)
      else 0 := by
  set v := diagPieceVec m i spec c step.castSucc l coeff
  unfold finalSide
  rw [tangent_add, tangent_add]
  have hread : tangent (∑ reg : Fin (U m i),
      (MvPolynomial.X (ParamIdx.finalRead c₀ l₀ reg) : Param (ParamIdx m i spec)) •
        allReg m i spec α β reg.val) v = 0 := by
    rw [jrf_tangent_sum]
    exact Finset.sum_eq_zero fun reg _ => by rw [jrf_tangent_smul_X]; simp [v, diagPieceVec]
  have hlast : tangent (diagPiecePoly m i spec c₀ (Fin.last (tail m)) l₀) v = 0 := by
    unfold diagPiecePoly; rw [jrf_tangent_sum]
    exact Finset.sum_eq_zero fun j _ => by
      split_ifs
      · rw [jrf_tangent_smul_X]
        have hne : Fin.last (tail m) ≠ step.castSucc := by
          intro heq; have := congrArg Fin.val heq; simp only [Fin.val_last, Fin.val_castSucc] at this; omega
        simp [v, diagPieceVec, hne]
      · exact jrf_tangent_zero v
  rw [hread, hlast, add_zero, add_zero]
  set k := depth m - 6 - tail m + step.val
  have hk_lt : k < depth m - 6 := by omega
  have hshort : depth m - 6 - tail m ≤ k := by omega
  have hstep_prop := tangent_chainReg_propagate_short (spec := spec) (α := α) (β := β) (v := v)
    rfl c₀ l₀ (k₁ := k + 1) (k₂ := depth m - 6)
    (by omega) (by omega) le_rfl
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun s₀ hs_lo _ j => by
      have hne : s₀.castSucc ≠ step.castSucc := by
        intro heq; have := congrArg Fin.val heq; dsimp only [Fin.val_castSucc] at this; omega
      simp [v, diagPieceVec, hne])
  rw [hstep_prop]
  rw [tangent_chainReg_succ_short hk_lt hshort c₀ l₀ rfl]
  have hprev0 : tangent (chainReg m i spec α β k c₀ l₀) v = 0 :=
    tangent_chainReg_zero_of_lt hwf rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) k (by omega)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun s₀ hs₀ c₁ l₁ j => by
        have hne : s₀ ≠ step.castSucc := by
          intro heq; subst heq; dsimp only [Fin.val_castSucc] at hs₀; omega
        simp [v, diagPieceVec, hne]) c₀ l₀
  have hft : tangent (if k = 0 then
      ∑ l', ∑ inst', ∑ t,
        (MvPolynomial.X (ParamIdx.tmplRead c₀ l₀ l' inst' t) : Param (ParamIdx m i spec)) •
          tmplReg m i spec α β t.val l' inst'
    else
      ∑ reg : Fin (U m i),
        if reg.val < nAt m i (7 + k) then
          (MvPolynomial.X (ParamIdx.layerF ⟨k, hk_lt⟩ c₀ l₀ reg) : Param (ParamIdx m i spec)) •
            allReg m i spec α β reg.val
        else 0) v = 0 := by
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]; simp_rw [jrf_tangent_sum]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by rw [jrf_tangent_smul_X]; simp [v, diagPieceVec]
    · simp only [hk0, ↓reduceIte, jrf_tangent_sum]
      exact Finset.sum_eq_zero fun _ _ => by
        split_ifs
        · rw [jrf_tangent_smul_X]; simp [v, diagPieceVec]
        · exact jrf_tangent_zero v
  have hgt : tangent (∑ reg : Fin (U m i),
      if reg.val < nAt m i (7 + k) then
        (MvPolynomial.X (ParamIdx.layerG ⟨k, hk_lt⟩ c₀ l₀ reg) : Param (ParamIdx m i spec)) •
          allReg m i spec α β reg.val
      else 0) v = 0 := by
    rw [jrf_tangent_sum]
    exact Finset.sum_eq_zero fun _ _ => by
      split_ifs
      · rw [jrf_tangent_smul_X]; simp [v, diagPieceVec]
      · exact jrf_tangent_zero v
  rw [hprev0, tangent_add, hft, hgt, zero_add, zero_add, mul_zero, add_zero]
  have hs_eq : (⟨k - (depth m - 6 - tail m), by omega⟩ : Fin (tail m)) = step :=
    Fin.ext (by dsimp; omega)
  rw [hs_eq]
  by_cases hcl : c₀ = c ∧ l₀ = l
  · rw [ite_eq_left hcl, hcl.1, hcl.2]
    rw [← mul_assoc, ← pow_add]
    have hexp :
        (∑ j ∈ Finset.Ico (k + 1) (depth m - 6),
          if hj : depth m - 6 - tail m ≤ j ∧ j < depth m - 6 then
            jumpGamma m i c ⟨j - (depth m - 6 - tail m), by omega⟩
          else 0) + jumpGamma m i c step =
        zStart m i c step.castSucc l.val - zStart m i c (Fin.last (tail m)) l.val := by
      have h1 := sum_jumpGamma_eq_zStart_sub m i c l.val htail (hmono c) step.castSucc
      have hk_eq : depth m - 6 - tail m + step.castSucc.val = k := rfl
      rw [hk_eq] at h1
      rw [← h1]
      have hcons : Finset.Ico k (depth m - 6) = insert k (Finset.Ico (k + 1) (depth m - 6)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnm : k ∉ Finset.Ico (k + 1) (depth m - 6) := by simp
      rw [hcons, Finset.sum_insert hnm, dite_eq_left ⟨hshort, hk_lt⟩, hs_eq, add_comm]
    rw [hexp]
  · rw [ite_eq_right hcl]
    have hdz : tangent (diagPiecePoly m i spec c₀ step.castSucc l₀) v = 0 := by
      unfold diagPiecePoly; rw [jrf_tangent_sum]
      exact Finset.sum_eq_zero fun j _ => by
        split_ifs
        · rw [jrf_tangent_smul_X]; simp [v, diagPieceVec, hcl]
        · exact jrf_tangent_zero v
    rw [hdz, mul_zero, mul_zero]

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
