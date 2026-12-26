import SegmentTransfer.CircuitLayers

/-!
# Symbolic Circuit Stages 3–4 for `SEGMENT-TRANSFER` (`ScheduleBuild`)

Completes the symbolic circuit over `Param (ParamIdx m i spec)` from `Stage2Data`:
1. `finalSide` and `freeSide`: linear combinations of `allReg` and diagonal controls
   (0 extra gates, `natDegree < capacity m i`).
2. `build_stage3A`: actual rows grouped by `y = rowOf m i c (Fin.last (tail m))`,
   using the paired-product trick `A_y = min P_y (R/2 - rowLength)`, `Q_y = P_y - A_y`,
   and Horner in `X^{rowLength}`.
3. `build_stage3B`: free group (`P = 0, L_f = S * U, A_f = 0, Q_f = 0`) using the
   paired-product trick and Horner in `X^{S * U}`.
4. `build_stage4A`: exact subtraction of `baseVal` via telescoping short steps and
   binary-doubling geometric sums `G_j = ∑_{l < M} (2^j * η^{-rowLength} * X^{rowLength + 1})^l`.
5. `build_stage4B`: cell gaps and top block via `reachable_shifted_block` with `a = A₀ m i`.
6. `build_circuit`: combines Stages 0–4 into `CircuitData`, proving:
   - `Schedule (R m i) (MvPolynomial.X .eps) (start _) n circuitPoly` with `n ≤ m`,
   - `circuitPoly.natDegree ≤ R m i`,
   - `baseVal circuitPoly = 0`,
   - exact formula for `tangent circuitPoly v` when `v .eps = 0`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open MultiplicationBudget.BudgetAsymptotics
open MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateVerify
open Polynomial

noncomputable section

/-! ## Section 1: Basic Helper Lemmas -/

private lemma baseVal_zero {σ : Type*} [Fintype σ] : baseVal (0 : (Param σ)[X]) = 0 := by
  simp [baseVal]

private lemma baseVal_neg {σ : Type*} [Fintype σ] (P : (Param σ)[X]) :
    baseVal (-P) = -baseVal P := by
  simp [baseVal]

private lemma baseVal_sum {σ : Type*} [Fintype σ] {ι : Type*} (s : Finset ι)
    (f : ι → (Param σ)[X]) : baseVal (∑ x ∈ s, f x) = ∑ x ∈ s, baseVal (f x) := by
  unfold baseVal; rw [Polynomial.map_sum]

private lemma baseVal_pow {σ : Type*} [Fintype σ] (P : (Param σ)[X]) (n : ℕ) :
    baseVal (P ^ n) = baseVal P ^ n := by
  unfold baseVal; rw [Polynomial.map_pow]

private lemma baseVal_X_pow {σ : Type*} [Fintype σ] (n : ℕ) :
    baseVal ((X : (Param σ)[X]) ^ n) = (X : ℝ[X]) ^ n := by
  simp [baseVal]

private lemma baseVal_liftP {σ : Type*} [Fintype σ] (p : ℝ[X]) :
    baseVal (liftP (σ := σ) p) = p := baseVal_map_C p

private lemma tangent_zero {σ : Type*} [Fintype σ] (v : Point σ) :
    tangent (0 : (Param σ)[X]) v = 0 := by
  ext j; rw [coeff_tangent]; change (Circuit.slope (0 : Param σ)) v = 0
  simp [Circuit.slope]

private lemma tangent_neg {σ : Type*} [Fintype σ] (P : (Param σ)[X]) (v : Point σ) :
    tangent (-P) v = -tangent P v := by
  ext j
  have h1 : tangent (P + (-P)) v = tangent P v + tangent (-P) v := tangent_add _ _ _
  rw [add_neg_cancel, tangent_zero] at h1
  have h2 := congrArg (fun p : ℝ[X] => p.coeff j) h1
  simp only [Polynomial.coeff_zero, Polynomial.coeff_add] at h2
  simp only [Polynomial.coeff_neg]; linarith

private lemma tangent_sum {σ : Type*} [Fintype σ] {ι : Type*} (s : Finset ι)
    (f : ι → (Param σ)[X]) (v : Point σ) :
    tangent (∑ x ∈ s, f x) v = ∑ x ∈ s, tangent (f x) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tangent_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, tangent_add, ih, Finset.sum_insert ha]

private lemma tangent_liftP {σ : Type*} [Fintype σ] (p : ℝ[X]) (v : Point σ) :
    tangent (liftP (σ := σ) p) v = 0 := tangent_map_C p v

private lemma tangent_fixed_mul {σ : Type*} [Fintype σ] (p : ℝ[X]) (Q : (Param σ)[X])
    (v : Point σ) : tangent (p.map MvPolynomial.C * Q) v = p * tangent Q v := by
  rw [tangent_mul, tangent_map_C, baseVal_map_C]; ring

private lemma tangent_mul_fixed {σ : Type*} [Fintype σ] (Q : (Param σ)[X]) (p : ℝ[X])
    (v : Point σ) : tangent (Q * p.map MvPolynomial.C) v = tangent Q v * p := by
  rw [tangent_mul, tangent_map_C, baseVal_map_C]; ring

private lemma tangent_C_mul {σ : Type*} [Fintype σ] (c : ℝ) (Q : (Param σ)[X])
    (v : Point σ) : tangent (C (MvPolynomial.C c) * Q) v = C c * tangent Q v := by
  simpa [Polynomial.map_C] using tangent_fixed_mul (C c) Q v

private lemma tangent_smul_X {σ : Type*} [Fintype σ] (e : σ) (Q : (Param σ)[X])
    (v : Point σ) : tangent ((MvPolynomial.X e : Param σ) • Q) v =
      C (v e) * baseVal Q := by
  ext j
  rw [coeff_tangent, show ((MvPolynomial.X e : Param σ) • Q).coeff j = MvPolynomial.X e * Q.coeff j from rfl,
      slope_mul]
  change MvPolynomial.constantCoeff (MvPolynomial.X e) * slope (Q.coeff j) v +
      MvPolynomial.constantCoeff (Q.coeff j) * slope (MvPolynomial.X e) v = _
  rw [MvPolynomial.constantCoeff_X, zero_mul, zero_add, slope_X, Polynomial.coeff_C_mul, coeff_baseVal]
  have hcc : MvPolynomial.constantCoeff (Q.coeff j) = MvPolynomial.eval 0 (Q.coeff j) :=
    (DFunLike.congr_fun MvPolynomial.eval_zero (Q.coeff j)).symm
  rw [hcc, ContinuousLinearMap.proj_apply]
  ring

lemma U_le_W {m : ℕ} {i : Fin 8} (_h : Setup m i) : U m i ≤ W m i := by
  unfold U W
  have h1 : n₇ m i ≤ max (maxInitial i * M₀ m i) (n₇ m i) := le_max_right _ _
  have h2 : (depth m - 6) * A m i ≤ ∑ z ∈ Finset.range (depth m - 6), stepWidth (n₇ m i) (A m i) z := by
    have := Finset.sum_le_sum (s := Finset.range (depth m - 6))
      (f := fun _ => A m i) (g := fun z => stepWidth (n₇ m i) (A m i) z)
      (fun z _ => by unfold stepWidth; omega)
    simpa [Finset.sum_const, smul_eq_mul] using this
  omega

lemma cap_le_six_N (i : Fin 8) : (table i).cap ≤ 6 * N i := by
  fin_cases i <;> decide

lemma long_base_bound_le_W {m : ℕ} {i : Fin 8} (h : Setup m i) :
    bCap m i 6 + ∑ z ∈ Finset.range (depth m - 6 - tail m), eAt m i (7 + z) ≤ W m i := by
  have hdl := h.room.depth_lower
  have htail_ge : 3 ≤ tail m := by
    have hq : (256 : ℝ) ≤ (q m : ℝ) := by rw [q_cast]; exact h.room.big.trans h.room.grid_large
    have hqn : 256 ≤ q m := by exact_mod_cast hq
    unfold q at hqn
    by_contra hlt
    have h2 : tail m ≤ 2 := by omega
    have : 2 ^ tail m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) h2
    omega
  have hb6_le : bCap m i 6 ≤ 6 * n₇ m i := by
    unfold bCap n₇
    simp only [Nat.sub_self, pow_zero, mul_one]
    calc (table i).cap * M₀ m i ≤ (6 * N i) * M₀ m i := Nat.mul_le_mul_right _ (cap_le_six_N i)
      _ = 6 * (N i * M₀ m i) := by ring
  unfold W
  have hsplit : ∑ z ∈ Finset.range (depth m - 6), stepWidth (n₇ m i) (A m i) z =
      (∑ z ∈ Finset.range (depth m - 6 - tail m), stepWidth (n₇ m i) (A m i) z) +
      (∑ z ∈ Finset.range (tail m), stepWidth (n₇ m i) (A m i) ((depth m - 6 - tail m) + z)) := by
    conv_lhs => rw [show depth m - 6 = (depth m - 6 - tail m) + tail m by omega]
    rw [Finset.sum_range_add]
  have heq_e : ∀ z, eAt m i (7 + z) = stepWidth (n₇ m i) (A m i) z := fun z => by
    unfold eAt; simp
  simp_rw [heq_e]
  have htail_sum : 6 * n₇ m i ≤
      ∑ z ∈ Finset.range (tail m), stepWidth (n₇ m i) (A m i) ((depth m - 6 - tail m) + z) := by
    have h1 := Finset.sum_le_sum (s := Finset.range (tail m))
      (f := fun _ => 2 * n₇ m i)
      (g := fun z => stepWidth (n₇ m i) (A m i) ((depth m - 6 - tail m) + z))
      (fun z _ => by unfold stepWidth; omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    have h2 : 6 * n₇ m i ≤ tail m * (2 * n₇ m i) := by
      have := Nat.mul_le_mul_right (n₇ m i) (show 6 ≤ tail m * 2 by omega)
      linarith
    exact h2.trans h1
  rw [hsplit]
  omega

lemma natDegree_allReg_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (hN : spec.N = N i) (hu : spec.u = u i) (α β : ℝ)
    {r : ℕ} (hr : r < U m i) :
    (allReg m i spec α β r).natDegree < capacity m i := by
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  have hA_pos : 0 < A m i := Nat.mul_pos (by unfold S; positivity) h.room.starting.1
  have hdl := h.room.depth_lower
  unfold allReg
  by_cases hr7 : r < n₇ m i
  · simp only [hr7, ↓reduceIte, hM0_pos, ↓reduceDIte]
    have hdiv : r / M₀ m i < spec.N := by
      rw [hN]; exact Nat.div_lt_of_lt_mul (by unfold n₇ at hr7; rwa [mul_comm])
    exact (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β hdiv _ _).trans_le
      (by simpa [bCap_depth] using bCap_mono m i (show 6 ≤ depth m by omega))
  · simp only [hr7, ↓reduceIte, hA_pos, ↓reduceDIte]
    have hq_lt : (r - n₇ m i) / A m i < depth m - 6 := by
      apply Nat.div_lt_of_lt_mul
      unfold U at hr
      rw [mul_comm]; omega
    exact (natDegree_chainReg_lt h hwf hdeg hN hu α β _ (by omega) _ _).trans_le
      (by simpa [bCap_depth] using bCap_mono m i (show 6 + ((r - n₇ m i) / A m i + 1) ≤ depth m by omega))

lemma allReg_mem {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hN : spec.N = N i) {α β : ℝ}
    {s0 : Stage0Data m i spec} {s1 : Stage1Data m i spec α β s0}
    (s2 : Stage2Data m i spec α β s0 s1)
    {r : ℕ} (hr : r < U m i) :
    allReg m i spec α β r ∈ s2.V := by
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  have hA_pos : 0 < A m i := Nat.mul_pos (by unfold S; positivity) h.room.starting.1
  unfold allReg
  by_cases hr7 : r < n₇ m i
  · simp only [hr7, ↓reduceIte, hM0_pos, ↓reduceDIte]
    have hdiv : r / M₀ m i < spec.N := by
      rw [hN]; exact Nat.div_lt_of_lt_mul (by unfold n₇ at hr7; rwa [mul_comm])
    exact s2.reach.le (s1.reg_mem _ hdiv _ _)
  · simp only [hr7, ↓reduceIte, hA_pos, ↓reduceDIte]
    have hq_lt : (r - n₇ m i) / A m i < depth m - 6 := by
      apply Nat.div_lt_of_lt_mul
      unfold U at hr
      rw [mul_comm]; omega
    exact s2.chain_mem _ (by omega) _ _

lemma zStart_shift_l (m : ℕ) (i : Fin 8) (c : Fin (S m)) (step : Fin (tail m + 1)) (l : ℕ) :
    zStart m i c step l = zStart m i c step 0 + l * rowLength m i := by
  unfold zStart; omega

lemma zStart_add_jumpGamma {m : ℕ} {i : Fin 8} (h : Setup m i)
    (c : Fin (S m)) (step : Fin (tail m)) (l : ℕ) :
    zStart m i c step.succ l + jumpGamma m i c step = zStart m i c step.castSucc l := by
  have hpos : 0 < chunkPieceW m i c.val step.succ := by
    unfold chunkPieceW
    have hne : ¬ (step.succ).val = 0 := by simp
    simp only [hne, ↓reduceIte]
    unfold stepWidth
    have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
    have hN_pos : 0 < N i := by fin_cases i <;> decide
    have hn7_pos : 0 < n₇ m i := Nat.mul_pos hN_pos hM0_pos
    omega
  have hj := h.jump_ge c step
  unfold jumpGamma at hj ⊢
  have hsub : zStart m i c step.succ 0 ≤ zStart m i c step.castSucc 0 := by omega
  rw [zStart_shift_l m i c step.succ l, zStart_shift_l m i c step.castSucc l]
  omega

lemma zStart_le_free_add_rowsH {m : ℕ} {i : Fin 8} (h : Setup m i)
    (c : Fin (S m)) (step : Fin (tail m + 1)) (l : Fin (repeats m i)) :
    zStart m i c step l.val ≤ free m i + rows m * H m i := by
  unfold zStart
  have hfit := h.local_fit c step
  have hy : (rowOf m i c step).val + 1 ≤ rows m := (rowOf m i c step).isLt
  have hl : l.val + 1 ≤ repeats m i := l.isLt
  have hrow : l.val * rowLength m i + localStart m i c step ≤ H m i := by
    unfold H
    calc l.val * rowLength m i + localStart m i c step
        ≤ l.val * rowLength m i + rowLength m i := by omega
      _ = (l.val + 1) * rowLength m i := by ring
      _ ≤ repeats m i * rowLength m i := Nat.mul_le_mul_right _ hl
  have htot : H m i * (rowOf m i c step).val + (l.val * rowLength m i + localStart m i c step) ≤
      rows m * H m i := by
    calc H m i * (rowOf m i c step).val + (l.val * rowLength m i + localStart m i c step)
        ≤ H m i * (rowOf m i c step).val + H m i := by omega
      _ = ((rowOf m i c step).val + 1) * H m i := by ring
      _ ≤ rows m * H m i := Nat.mul_le_mul_right _ hy
  omega

lemma zStart_add_mul_rl_le {m : ℕ} {i : Fin 8} (h : Setup m i)
    (c : Fin (S m)) (step : Fin (tail m + 1)) (l : ℕ) (hl : l < repeats m i) :
    zStart m i c step 0 + l * rowLength m i ≤ free m i + rows m * H m i := by
  rw [← zStart_shift_l m i c step l]
  exact zStart_le_free_add_rowsH h c step ⟨l, hl⟩

lemma zStart_mul_eta_eq {m : ℕ} {i : Fin 8} (h : Setup m i) {η : ℝ} (hη : η ≠ 0)
    (c : Fin (S m)) (l : Fin (repeats m i)) :
    η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val) =
      η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ 0) *
      (η⁻¹ ^ rowLength m i) ^ l.val := by
  have hle : zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val ≤ R m i := by
    have h1 := zStart_le_free_add_rowsH h c ⟨0, Nat.zero_lt_succ _⟩ l
    have h2 := h.baseSub_le
    omega
  have hshift := zStart_shift_l m i c ⟨0, Nat.zero_lt_succ _⟩ l.val
  have hsub : R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ 0 =
      (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val) + l.val * rowLength m i := by omega
  have hmul : η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ 0) =
      η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val) * (η ^ rowLength m i) ^ l.val := by
    rw [hsub, pow_add, ← pow_mul, mul_comm (rowLength m i) l.val]
  have hinv_pow : (η ^ rowLength m i) ^ l.val * (η⁻¹ ^ rowLength m i) ^ l.val = 1 := by
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hη, one_pow, one_pow]
  rw [hmul, mul_assoc, hinv_pow, mul_one]

/-! ## Section 2: Base Telescoping for Short Tail Layers -/

lemma baseVal_chainReg_short_step {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (α β : ℝ) (c : Fin (S m)) (step : Fin (tail m)) (l : Fin (repeats m i)) :
    let k := (depth m - 6 - tail m) + step.val
    baseVal (chainReg m i spec α β (k + 1) c l) =
      (X : ℝ[X]) ^ (jumpGamma m i c step) * baseVal (chainReg m i spec α β k c l) +
      layerD m i α β k c l.val * (X : ℝ[X]) ^ l.val := by
  intro k
  have hdl := h.room.depth_lower
  have hk : k < depth m - 6 := by dsimp only [k]; omega
  have hnotlong : ¬ k < depth m - 6 - tail m := by dsimp only [k]; omega
  have hsub : k - (depth m - 6 - tail m) = step.val := by dsimp only [k]; omega
  rw [chainReg]; simp only [hk, ↓reduceDIte, baseVal_corrected, baseVal_map_C]
  have hA_eq : layerA m i α β k c l.val = (X : ℝ[X]) ^ jumpGamma m i c step := by
    unfold layerA; simp only [hnotlong, ↓reduceIte, hsub, step.isLt, ↓reduceDIte]
  rw [hA_eq]
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  have hA_pos : 0 < A m i := Nat.mul_pos (by unfold S; positivity) h.room.starting.1
  have hflin0 : baseVal (
      (if k = 0 then
          ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
                (if hr : reg.val < n₇ m i then
                  if hM0 : 0 < M₀ m i then
                    tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                      ⟨(reg.val % M₀ m i) / repeats m i, by
                        have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                  else 0
                else
                  if hA : 0 < A m i then
                    if hq : (reg.val - n₇ m i) / A m i < k then
                      chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                        ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                          have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                          rwa [mul_comm])⟩
                        ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                    else 0
                  else 0)
            else 0) +
      (if hshort : depth m - 6 - tail m ≤ k then
          if hs : k - (depth m - 6 - tail m) < tail m + 1 then
            diagPiecePoly m i spec c ⟨k - (depth m - 6 - tail m), hs⟩ l
          else 0
        else 0)) = 0 := by
    rw [baseVal_add]
    have h1 : baseVal (if k = 0 then
          ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
                (if hr : reg.val < n₇ m i then
                  if hM0 : 0 < M₀ m i then
                    tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                      ⟨(reg.val % M₀ m i) / repeats m i, by
                        have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                  else 0
                else
                  if hA : 0 < A m i then
                    if hq : (reg.val - n₇ m i) / A m i < k then
                      chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                        ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                          have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                          rwa [mul_comm])⟩
                        ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                    else 0
                  else 0)
            else 0) = 0 := by
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        rw [baseVal_sum]; refine Finset.sum_eq_zero fun _ _ => ?_
        rw [baseVal_sum]; refine Finset.sum_eq_zero fun _ _ => ?_
        rw [baseVal_sum]; exact Finset.sum_eq_zero fun _ _ => baseVal_smul_X_eq_zero _ _
      · simp only [hk0, ↓reduceIte]
        rw [baseVal_sum]; refine Finset.sum_eq_zero fun reg _ => ?_
        by_cases hreg : reg.val < nAt m i (7 + k)
        · simp only [hreg, ↓reduceIte]; exact baseVal_smul_X_eq_zero _ _
        · simp only [hreg, ↓reduceIte, baseVal_zero]
    have h2 : baseVal (if hshort : depth m - 6 - tail m ≤ k then
          if hs : k - (depth m - 6 - tail m) < tail m + 1 then
            diagPiecePoly m i spec c ⟨k - (depth m - 6 - tail m), hs⟩ l
          else 0
        else 0) = 0 := by
      split_ifs
      · exact baseVal_diagPiecePoly _ _ _ _ _ _
      · exact baseVal_zero
      · exact baseVal_zero
    rw [h1, h2, add_zero]
  have hglin0 : baseVal (∑ reg : Fin (U m i),
      if reg.val < nAt m i (7 + k) then
        (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
          (if hr : reg.val < n₇ m i then
            if hM0 : 0 < M₀ m i then
              tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                ⟨(reg.val % M₀ m i) / repeats m i, by
                  have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            else 0
          else
            if hA : 0 < A m i then
              if hq : (reg.val - n₇ m i) / A m i < k then
                chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                  ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                    have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                    rwa [mul_comm])⟩
                  ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
              else 0
            else 0)
      else 0) = 0 := by
    rw [baseVal_sum]; refine Finset.sum_eq_zero fun reg _ => ?_
    by_cases hreg : reg.val < nAt m i (7 + k)
    · simp only [hreg, ↓reduceIte]; exact baseVal_smul_X_eq_zero _ _
    · simp only [hreg, ↓reduceIte, baseVal_zero]
  simp only [hnotlong, ↓reduceIte, baseVal_add, hflin0, hglin0, add_zero]
  simp [baseVal]

lemma baseVal_chainReg_telescope {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (α β : ℝ) (c : Fin (S m)) (l : Fin (repeats m i)) :
    (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
        baseVal (chainReg m i spec α β (depth m - 6) c l) =
      (X : ℝ[X]) ^ (zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val) *
        baseVal (chainReg m i spec α β (depth m - 6 - tail m) c l) +
      ∑ step : Fin (tail m),
        (X : ℝ[X]) ^ (zStart m i c step.succ l.val) *
          layerD m i α β ((depth m - 6 - tail m) + step.val) c l.val * (X : ℝ[X]) ^ l.val := by
  have hdl := h.room.depth_lower
  have hind : ∀ t (ht : t ≤ tail m),
      (X : ℝ[X]) ^ (zStart m i c ⟨t, Nat.lt_succ_of_le ht⟩ l.val) *
          baseVal (chainReg m i spec α β ((depth m - 6 - tail m) + t) c l) =
        (X : ℝ[X]) ^ (zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val) *
          baseVal (chainReg m i spec α β (depth m - 6 - tail m) c l) +
        ∑ step ∈ Finset.range t,
          if hs : step < tail m then
            (X : ℝ[X]) ^ (zStart m i c ⟨step + 1, Nat.succ_lt_succ hs⟩ l.val) *
              layerD m i α β ((depth m - 6 - tail m) + step) c l.val * (X : ℝ[X]) ^ l.val
          else 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t' ih =>
      have ht' : t' < tail m := by omega
      have hstep := baseVal_chainReg_short_step (spec := spec) h α β c ⟨t', ht'⟩ l
      have hjump := zStart_add_jumpGamma h c ⟨t', ht'⟩ l.val
      dsimp only at hstep
      rw [show (depth m - 6 - tail m) + (t' + 1) = (depth m - 6 - tail m) + t' + 1 by omega,
          hstep, mul_add, ← mul_assoc, ← pow_add]
      have hsucc_eq : (⟨t' + 1, Nat.lt_succ_of_le ht⟩ : Fin (tail m + 1)) = (⟨t', ht'⟩ : Fin (tail m)).succ := rfl
      have hcast_eq : (⟨t', ht'⟩ : Fin (tail m)).castSucc = (⟨t', Nat.lt_succ_of_le (le_of_lt ht')⟩ : Fin (tail m + 1)) := rfl
      rw [hsucc_eq, hjump, hcast_eq, ih (le_of_lt ht'), Finset.sum_range_succ]
      simp only [ht', ↓reduceDIte, Fin.succ_mk]
      ring
  have hfin := hind (tail m) le_rfl
  have heq_d : (depth m - 6 - tail m) + tail m = depth m - 6 := by omega
  rw [heq_d] at hfin
  rw [show Fin.last (tail m) = (⟨tail m, Nat.lt_succ_self _⟩ : Fin (tail m + 1)) by rfl, hfin]
  congr 1
  have h1 : (∑ s : Fin (tail m),
      (X : ℝ[X]) ^ zStart m i c s.succ l.val *
      layerD m i α β (depth m - 6 - tail m + s.val) c l.val *
      (X : ℝ[X]) ^ l.val) =
      ∑ step ∈ Finset.range (tail m),
        if hs : step < tail m then
          (X : ℝ[X]) ^ zStart m i c ⟨step + 1, by omega⟩ l.val *
          layerD m i α β (depth m - 6 - tail m + step) c l.val *
          (X : ℝ[X]) ^ l.val
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [s.isLt, ↓reduceDIte]
    rfl
  exact h1.symm

/-! ## Section 3: Final & Free Sides -/

def finalSide (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ)
    (c : Fin (S m)) (l : Fin (repeats m i)) : (Param (ParamIdx m i spec))[X] :=
  chainReg m i spec α β (depth m - 6) c l +
  (∑ reg : Fin (U m i),
    (MvPolynomial.X (ParamIdx.finalRead c l reg) : Param (ParamIdx m i spec)) •
      allReg m i spec α β reg.val) +
  diagPiecePoly m i spec c (Fin.last (tail m)) l

def freeSide (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ)
    (c : Fin (S m)) (l : Fin (repeats m i)) : (Param (ParamIdx m i spec))[X] :=
  (∑ reg : Fin (U m i),
    (MvPolynomial.X (ParamIdx.freeRead c l reg) : Param (ParamIdx m i spec)) •
      allReg m i spec α β reg.val) +
  ∑ j : Fin (U m i / repeats m i + 1),
    if j.val * repeats m i < U m i then
      (MvPolynomial.X (ParamIdx.diagFree c l j) : Param (ParamIdx m i spec)) •
        diagBasis m i spec j.val
    else 0

lemma finalSide_mem {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hN : spec.N = N i) {α β : ℝ}
    {s0 : Stage0Data m i spec} {s1 : Stage1Data m i spec α β s0}
    (s2 : Stage2Data m i spec α β s0 s1)
    (c : Fin (S m)) (l : Fin (repeats m i)) :
    finalSide m i spec α β c l ∈ s2.V := by
  refine Submodule.add_mem _ (Submodule.add_mem _ (s2.chain_mem _ le_rfl c l) ?_) ?_
  · refine Submodule.sum_mem _ fun reg _ => Submodule.smul_mem _ _ (allReg_mem h hN s2 reg.isLt)
  · exact diagPiecePoly_mem s0 (s1.reach.le.trans s2.reach.le) c _ l

lemma freeSide_mem {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hN : spec.N = N i) {α β : ℝ}
    {s0 : Stage0Data m i spec} {s1 : Stage1Data m i spec α β s0}
    (s2 : Stage2Data m i spec α β s0 s1)
    (c : Fin (S m)) (l : Fin (repeats m i)) :
    freeSide m i spec α β c l ∈ s2.V := by
  have hUW : U m i ≤ W m i := U_le_W h
  refine Submodule.add_mem _ ?_ ?_
  · refine Submodule.sum_mem _ fun reg _ => Submodule.smul_mem _ _ (allReg_mem h hN s2 reg.isLt)
  · refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · have hj_le : j.val ≤ W m i / repeats m i := by
        have := Nat.div_le_div_right hUW (c := repeats m i)
        omega
      exact Submodule.smul_mem _ _ (s1.reach.le.trans s2.reach.le (s0.diag_mem j.val hj_le))
    · exact Submodule.zero_mem _

lemma baseVal_finalSide {m : ℕ} {i : Fin 8} {spec : TemplateSpec} (α β : ℝ)
    (c : Fin (S m)) (l : Fin (repeats m i)) :
    baseVal (finalSide m i spec α β c l) = baseVal (chainReg m i spec α β (depth m - 6) c l) := by
  unfold finalSide
  rw [baseVal_add, baseVal_add, baseVal_diagPiecePoly, add_zero]
  have h0 : baseVal (∑ reg : Fin (U m i),
      (MvPolynomial.X (ParamIdx.finalRead c l reg) : Param (ParamIdx m i spec)) •
        allReg m i spec α β reg.val) = 0 := by
    unfold baseVal; rw [Polynomial.map_sum]
    exact Finset.sum_eq_zero fun _ _ => baseVal_smul_X_eq_zero _ _
  rw [h0, add_zero]

lemma baseVal_freeSide {m : ℕ} {i : Fin 8} {spec : TemplateSpec} (α β : ℝ)
    (c : Fin (S m)) (l : Fin (repeats m i)) :
    baseVal (freeSide m i spec α β c l) = 0 := by
  unfold freeSide
  rw [baseVal_add]
  have h1 : baseVal (∑ reg : Fin (U m i),
      (MvPolynomial.X (ParamIdx.freeRead c l reg) : Param (ParamIdx m i spec)) •
        allReg m i spec α β reg.val) = 0 := by
    unfold baseVal; rw [Polynomial.map_sum]
    exact Finset.sum_eq_zero fun _ _ => baseVal_smul_X_eq_zero _ _
  have h2 : baseVal (∑ j : Fin (U m i / repeats m i + 1),
      if j.val * repeats m i < U m i then
        (MvPolynomial.X (ParamIdx.diagFree c l j) : Param (ParamIdx m i spec)) •
          diagBasis m i spec j.val
      else 0) = 0 := by
    unfold baseVal; rw [Polynomial.map_sum]
    refine Finset.sum_eq_zero fun _ _ => ?_
    split_ifs
    · exact baseVal_smul_X_eq_zero _ _
    · simp
  rw [h1, h2, add_zero]

lemma natDegree_finalSide_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (hN : spec.N = N i) (hu : spec.u = u i) (α β : ℝ)
    (c : Fin (S m)) (l : Fin (repeats m i)) :
    (finalSide m i spec α β c l).natDegree < capacity m i := by
  have hdl := h.room.depth_lower
  have h1 : (chainReg m i spec α β (depth m - 6) c l).natDegree < capacity m i := by
    have := natDegree_chainReg_lt h hwf hdeg hN hu α β (depth m - 6) le_rfl c l
    rwa [show 6 + (depth m - 6) = depth m by omega, bCap_depth] at this
  have h2 : (∑ reg : Fin (U m i),
      (MvPolynomial.X (ParamIdx.finalRead c l reg) : Param (ParamIdx m i spec)) •
        allReg m i spec α β reg.val).natDegree ≤ capacity m i - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun reg _ =>
      (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (natDegree_allReg_lt h hwf hdeg hN hu α β reg.isLt))
  have h3 : (diagPiecePoly m i spec c (Fin.last (tail m)) l).natDegree ≤ capacity m i - 1 := by
    by_cases hw0 : chunkPieceW m i c.val (Fin.last (tail m)) = 0
    · have hz : diagPiecePoly m i spec c (Fin.last (tail m)) l = 0 := by
        unfold diagPiecePoly; exact Finset.sum_eq_zero fun _ _ => by simp [hw0]
      rw [hz]; simp
    · have hw_lt : chunkPieceW m i c.val (Fin.last (tail m)) ≤ capacity m i := by
        have htail_pos : 1 ≤ tail m := by
          have h1 : (256 : ℝ) ≤ (2 : ℝ) ^ tail m := by
            have := h.room.big.trans h.room.grid_large
            simpa [grid] using this
          by_contra hc; push Not at hc
          have ht0 : tail m = 0 := by omega
          simp [ht0] at h1
        let st : Fin (tail m) := ⟨tail m - 1, by omega⟩
        have hlast_eq : Fin.last (tail m) = st.succ := Fin.ext (by simp [st]; omega)
        have hge := h.jump_ge c st
        have hle := h.jump_le c st
        rw [← hlast_eq] at hge
        have hmono : bCap m i (depth m - tail m + st.val) ≤ bCap m i (depth m) :=
          bCap_mono m i (by have := h.room.depth_lower; dsimp only [st]; omega)
        exact hge.trans (hle.trans (hmono.trans_eq (bCap_depth m i)))
      exact Nat.le_sub_one_of_lt ((natDegree_diagPiecePoly_lt h.room.starting.1 c _ l (by omega)).trans_le hw_lt)
  have hcap_pos : 0 < capacity m i := by
    have := U_le_capacity h
    have : 0 < n₇ m i := Nat.mul_pos (by fin_cases i <;> decide) h.room.starting.2.1
    unfold U at *; omega
  unfold finalSide
  exact lt_of_le_of_lt
    ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (Nat.le_sub_one_of_lt h1) h2)) h3))
    (by omega)

lemma natDegree_freeSide_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (hN : spec.N = N i) (hu : spec.u = u i) (α β : ℝ)
    (c : Fin (S m)) (l : Fin (repeats m i)) :
    (freeSide m i spec α β c l).natDegree < capacity m i := by
  have hM_pos : 0 < repeats m i := h.room.starting.1
  have hU_cap : U m i ≤ capacity m i := U_le_capacity h
  have hcap_pos : 0 < capacity m i := by
    have : 0 < n₇ m i := Nat.mul_pos (by fin_cases i <;> decide) h.room.starting.2.1
    unfold U at hU_cap; omega
  have h1 : (∑ reg : Fin (U m i),
      (MvPolynomial.X (ParamIdx.freeRead c l reg) : Param (ParamIdx m i spec)) •
        allReg m i spec α β reg.val).natDegree ≤ capacity m i - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun reg _ =>
      (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (natDegree_allReg_lt h hwf hdeg hN hu α β reg.isLt))
  have h2 : (∑ j : Fin (U m i / repeats m i + 1),
      if j.val * repeats m i < U m i then
        (MvPolynomial.X (ParamIdx.diagFree c l j) : Param (ParamIdx m i spec)) •
          diagBasis m i spec j.val
      else 0).natDegree ≤ capacity m i - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    split_ifs with hj
    · obtain ⟨q, hq⟩ := repeats_dvd_U m i
      have hjq : j.val < q := by
        have h1 : j.val * repeats m i < q * repeats m i := by
          calc j.val * repeats m i < U m i := hj
            _ = repeats m i * q := hq
            _ = q * repeats m i := mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right h1
      have hjb : (j.val + 1) * repeats m i ≤ U m i := by
        calc (j.val + 1) * repeats m i ≤ q * repeats m i := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hjq)
          _ = repeats m i * q := mul_comm _ _
          _ = U m i := hq.symm
      exact (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt
        ((natDegree_diagBasis_lt hM_pos j.val).trans_le (hjb.trans hU_cap)))
    · simp
  unfold freeSide
  exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le h1 h2)) (by omega)

/-! ## Section 4: Stage 3A (Actual Rows) & Stage 3B (Free Group) -/

/-- Members of actual row `y : Fin (rows m)` at the last step. -/
def rowMembers (m : ℕ) (i : Fin 8) (y : Fin (rows m)) : List (Fin (S m)) :=
  ((Finset.univ : Finset (Fin (S m))).filter fun c => rowOf m i c (Fin.last (tail m)) = y).toList

lemma mem_rowMembers_iff (m : ℕ) (i : Fin 8) (y : Fin (rows m)) (c : Fin (S m)) :
    c ∈ rowMembers m i y ↔ rowOf m i c (Fin.last (tail m)) = y := by
  simp [rowMembers]

lemma rowMembers_nodup (m : ℕ) (i : Fin 8) (y : Fin (rows m)) :
    (rowMembers m i y).Nodup :=
  Finset.nodup_toList _

lemma sum_rowMembers_length (m : ℕ) (i : Fin 8) :
    ∑ y : Fin (rows m), (rowMembers m i y).length = S m := by
  have h1 : ∀ y : Fin (rows m), (rowMembers m i y).length =
      ((Finset.univ : Finset (Fin (S m))).filter fun c => rowOf m i c (Fin.last (tail m)) = y).card := by
    intro y; simp [rowMembers]
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · have : (Finset.univ.biUnion fun y : Fin (rows m) =>
        Finset.univ.filter fun c : Fin (S m) => rowOf m i c (Fin.last (tail m)) = y) = Finset.univ := by
      ext c; simp
    rw [this]; simp
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter] at hc1 hc2
    exact hne (hc1.2.symm.trans hc2.2)

private lemma sum_range_getElem_eq_sum_filter {α : Type*} [AddCommMonoid α] {β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → α) :
    ∑ j ∈ Finset.range s.toList.length,
      (if hj : j < s.toList.length then f (s.toList[j]'hj) else 0) =
    ∑ x ∈ s, f x := by
  have h1 : ∀ (L : List β),
      ∑ j ∈ Finset.range L.length, (if hj : j < L.length then f (L[j]'hj) else 0) = (L.map f).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, add_comm]
      congr 1
      rw [← ih]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      simp [Nat.succ_lt_succ hj', hj']
  rw [h1 s.toList, Finset.sum_map_toList]

/-- Helper: build all paired-sum monomials for a group `(A, p)` without depending on `l`. -/
private lemma build_group_monomials {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (s0 : Stage0Data m i spec)
    {V : Register (Param (ParamIdx m i spec))} (hV : s0.V ≤ V)
    (A : ℕ) (hA_le : A ≤ R m i) (k : ℕ) (p : ℕ → ℕ)
    (hAp_le : ∀ j < k, A + p j ≤ R m i)
    (hpair_le : ∀ j, 2 * j + 1 < k → (A + p (2 * j + 1)) + (A + p (2 * j)) ≤ R m i)
    (hodd_le : ∀ j, 2 * j < k → A + (A + p (2 * j)) ≤ R m i) :
    ∃ (W : Register (Param (ParamIdx m i spec))) (n : ℕ),
      n ≤ (2 * k + 1) * (2 * depth m + 65) ∧
      Reachable (R m i) (MvPolynomial.X .eps) V W n ∧
      ((X : (Param (ParamIdx m i spec))[X]) ^ A) ∈ W ∧
      (∀ j < k, ((X : (Param (ParamIdx m i spec))[X]) ^ (A + p j)) ∈ W) ∧
      (∀ j, 2 * j + 1 < k →
        ((X : (Param (ParamIdx m i spec))[X]) ^ (A + p (2 * j + 1)) *
          (X : (Param (ParamIdx m i spec))[X]) ^ (A + p (2 * j))) ∈ W) ∧
      (∀ j, 2 * j < k →
        ((X : (Param (ParamIdx m i spec))[X]) ^ A *
          (X : (Param (ParamIdx m i spec))[X]) ^ (A + p (2 * j))) ∈ W) := by
  obtain ⟨W0, n0, hn0, hr0, hXA⟩ := reachable_monomial_from_stage0 h s0 hV A hA_le
  have h1 : ∀ t ≤ k, ∃ (W1 : Register (Param (ParamIdx m i spec))) (n1 : ℕ),
      n1 ≤ t * (2 * depth m + 65) ∧
      Reachable (R m i) (MvPolynomial.X .eps) W0 W1 n1 ∧
      ∀ j < t, ((X : (Param (ParamIdx m i spec))[X]) ^ (A + p j)) ∈ W1 := by
    intro t ht
    induction t with
    | zero => exact ⟨W0, 0, by simp, .refl W0, fun _ hj => by omega⟩
    | succ t' ih =>
      obtain ⟨Wa, na, hna, hra, hma⟩ := ih (by omega)
      obtain ⟨Wb, nb, hnb, hrb, hmb⟩ := reachable_monomial_from_stage0 h s0
        (hV.trans (hr0.trans hra).le) (A + p t') (hAp_le t' (by omega))
      refine ⟨Wb, na + nb, by rw [Nat.succ_mul]; omega, hra.trans hrb, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · exact hmb
      · exact hrb.le (hma j hlt)
  obtain ⟨W1, n1, hn1, hr1, hm1⟩ := h1 k le_rfl
  have h2 : ∀ t ≤ k / 2, ∃ (W2 : Register (Param (ParamIdx m i spec))) (n2 : ℕ),
      n2 ≤ t * (2 * depth m + 65) ∧
      Reachable (R m i) (MvPolynomial.X .eps) W1 W2 n2 ∧
      ∀ j < t, ((X : (Param (ParamIdx m i spec))[X]) ^ (A + p (2 * j + 1)) *
        (X : (Param (ParamIdx m i spec))[X]) ^ (A + p (2 * j))) ∈ W2 := by
    intro t ht
    induction t with
    | zero => exact ⟨W1, 0, by simp, .refl W1, fun _ hj => by omega⟩
    | succ t' ih =>
      obtain ⟨Wa, na, hna, hra, hma⟩ := ih (by omega)
      obtain ⟨Wb, nb, hnb, hrb, hmb⟩ := reachable_monomial_from_stage0 h s0
        (hV.trans ((hr0.trans hr1).trans hra).le) ((A + p (2 * t' + 1)) + (A + p (2 * t')))
        (hpair_le t' (by omega))
      refine ⟨Wb, na + nb, by rw [Nat.succ_mul]; omega, hra.trans hrb, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · simpa [pow_add] using hmb
      · exact hrb.le (hma j hlt)
  obtain ⟨W2, n2, hn2, hr2, hm2⟩ := h2 (k / 2) le_rfl
  have h3 : ∀ t ≤ (k + 1) / 2, ∃ (W3 : Register (Param (ParamIdx m i spec))) (n3 : ℕ),
      n3 ≤ t * (2 * depth m + 65) ∧
      Reachable (R m i) (MvPolynomial.X .eps) W2 W3 n3 ∧
      ∀ j < t, ((X : (Param (ParamIdx m i spec))[X]) ^ A *
        (X : (Param (ParamIdx m i spec))[X]) ^ (A + p (2 * j))) ∈ W3 := by
    intro t ht
    induction t with
    | zero => exact ⟨W2, 0, by simp, .refl W2, fun _ hj => by omega⟩
    | succ t' ih =>
      obtain ⟨Wa, na, hna, hra, hma⟩ := ih (by omega)
      obtain ⟨Wb, nb, hnb, hrb, hmb⟩ := reachable_monomial_from_stage0 h s0
        (hV.trans (((hr0.trans hr1).trans hr2).trans hra).le) (A + (A + p (2 * t')))
        (hodd_le t' (by omega))
      refine ⟨Wb, na + nb, by rw [Nat.succ_mul]; omega, hra.trans hrb, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · simpa [pow_add] using hmb
      · exact hrb.le (hma j hlt)
  obtain ⟨W3, n3, hn3, hr3, hm3⟩ := h3 ((k + 1) / 2) le_rfl
  have htot : n0 + n1 + n2 + n3 ≤ (2 * k + 1) * (2 * depth m + 65) := by
    have hmul : (1 + k + k / 2 + (k + 1) / 2) * (2 * depth m + 65) = (2 * k + 1) * (2 * depth m + 65) := by
      congr 1; omega
    calc n0 + n1 + n2 + n3
        ≤ 1 * (2 * depth m + 65) + k * (2 * depth m + 65) + (k / 2) * (2 * depth m + 65) +
            ((k + 1) / 2) * (2 * depth m + 65) := by omega
      _ = (1 + k + k / 2 + (k + 1) / 2) * (2 * depth m + 65) := by ring
      _ = (2 * k + 1) * (2 * depth m + 65) := hmul
  exact ⟨W3, n0 + n1 + n2 + n3, htot, ((hr0.trans hr1).trans hr2).trans hr3,
    hr3.le (hr2.le (hr1.le hXA)),
    fun j hj => hr3.le (hr2.le (hm1 j hj)),
    fun j hj => hr3.le (hm2 j (by omega)),
    fun j hj => hm3 j (by omega)⟩

/-- Stage 3A data: actual row polynomials `rowPoly y` for all `y : Fin (rows m)`. -/
structure Stage3AData (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β η : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0)
    (s2 : Stage2Data m i spec α β s0 s1) where
  V : Register (Param (ParamIdx m i spec))
  gates : ℕ
  reach : Reachable (R m i) (MvPolynomial.X .eps) s2.V V gates
  gates_le : gates ≤
    (2 * S m + 2 * rows m + 1) * (2 * depth m + 65) +
    repeats m i * (S m / 2 + rows m) + rows m * (repeats m i + 1)
  rowPoly : Fin (rows m) → (Param (ParamIdx m i spec))[X]
  rowPoly_mem : ∀ y, rowPoly y ∈ V
  rowPoly_deg : ∀ y, (rowPoly y).natDegree ≤ R m i
  rowPoly_base : ∀ y,
    baseVal (rowPoly y) =
      ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
        ∑ l : Fin (repeats m i),
          C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
          (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
          baseVal (chainReg m i spec α β (depth m - 6) c l)
  rowPoly_tan : ∀ y (v : Point (ParamIdx m i spec)), v .eps = 0 →
    tangent (rowPoly y) v =
      ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
        ∑ l : Fin (repeats m i),
          C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
          (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
          tangent (finalSide m i spec α β c l) v

set_option maxHeartbeats 600000 in
theorem build_stage3A {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (hN : spec.N = N i) (hu : spec.u = u i) (α β η : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0)
    (s2 : Stage2Data m i spec α β s0 s1) :
    Nonempty (Stage3AData m i spec α β η s0 s1 s2) := by
  have hM_pos : 0 < repeats m i := h.room.starting.1
  have hrl_le_H : rowLength m i ≤ H m i := by
    unfold H; simpa using Nat.mul_le_mul_right (rowLength m i) hM_pos
  obtain ⟨W0, n0, hn0, hr0, hXrl⟩ :=
    reachable_monomial_from_stage0 h s0 (s1.reach.le.trans s2.reach.le) (rowLength m i)
      (by have := h.actual_capL; omega)
  have hbuild_one : ∀ (y : Fin (rows m)) (Vy : Register (Param (ParamIdx m i spec))),
      W0 ≤ Vy →
      ∃ (Wy : Register (Param (ParamIdx m i spec))) (ny : ℕ) (Py : (Param (ParamIdx m i spec))[X]),
        ny ≤ (2 * (rowMembers m i y).length + 2) * (2 * depth m + 65) +
          repeats m i * (((rowMembers m i y).length + 1) / 2) + (repeats m i + 1) ∧
        Reachable (R m i) (MvPolynomial.X .eps) Vy Wy ny ∧
        Py ∈ Wy ∧ Py.natDegree ≤ R m i ∧
        baseVal Py =
          ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
            ∑ l : Fin (repeats m i),
              C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
              (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
              baseVal (chainReg m i spec α β (depth m - 6) c l) ∧
        ∀ v : Point (ParamIdx m i spec), v .eps = 0 →
          tangent Py v =
            ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
              ∑ l : Fin (repeats m i),
                C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
                (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
                tangent (finalSide m i spec α β c l) v := by
    intro y Vy hVy
    set mems := rowMembers m i y
    set k := mems.length
    by_cases hk0 : k = 0
    · have hempty : ((Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y)) = ∅ := by
        have hnil : mems = [] := List.eq_nil_of_length_eq_zero hk0
        ext c; simp only [Finset.notMem_empty, iff_false]
        intro hc
        have hc' : c ∈ mems := (mem_rowMembers_iff m i y c).mpr (Finset.mem_filter.mp hc).2
        rw [hnil] at hc'; exact List.not_mem_nil hc'
      exact ⟨Vy, 0, 0, by simp [hk0], .refl Vy, Submodule.zero_mem _, by simp,
        by rw [hempty]; simp [baseVal], fun _ _ => by rw [hempty]; simp [tangent]⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hc0_mem : mems[0]'hkpos ∈ mems := List.getElem_mem hkpos
      have hc0_row : rowOf m i (mems[0]'hkpos) (Fin.last (tail m)) = y := (mem_rowMembers_iff m i y _).mp hc0_mem
      have hP_cap : free m i + y.val * H m i + H m i + capacity m i < R m i := by
        simpa [hc0_row] using h.actual_cap1 (mems[0]'hkpos)
      set P_y := free m i + y.val * H m i
      set L_g := rowLength m i
      set A_y := min P_y (R m i / 2 - L_g)
      set Q_y := P_y - A_y
      have hQA : Q_y + A_y = P_y := Nat.sub_add_cancel (min_le_left _ _)
      have hpc := paired_product_caps hP_cap h.actual_cap2 hrl_le_H h.actual_capL h.actual_capLb
      let p : ℕ → ℕ := fun j =>
        if hj : j < k then localStart m i (mems[j]'hj) (Fin.last (tail m)) else 0
      have hp_le : ∀ j, p j ≤ L_g := fun j => by
        dsimp only [p]; split_ifs with hj
        · have := h.local_fit (mems[j]'hj) (Fin.last (tail m)); omega
        · omega
      have hs0_Vy : s0.V ≤ Vy := ((s1.reach.le.trans s2.reach.le).trans hr0.le).trans hVy
      obtain ⟨Wm, nm, hnm, hrm, hXA, hXp, hXpair, hXodd⟩ :=
        build_group_monomials h s0 hs0_Vy A_y (by have := hpc 0 0 (by omega) (by omega); omega) k p
          (fun j _ => by have := hpc (p j) 0 (hp_le j) (by omega); omega)
          (fun j _ => by have := hpc (p (2 * j + 1)) (p (2 * j)) (hp_le _) (hp_le _); omega)
          (fun j _ => by have := hpc (p (2 * j)) 0 (hp_le _) (by omega); omega)
      obtain ⟨Wq, nq, hnq, hrq, hXQ⟩ :=
        reachable_monomial_from_stage0 h s0 (hs0_Vy.trans hrm.le) Q_y (by omega)
      set dOut := max (A_y + L_g + capacity m i) (2 * capacity m i)
      have hbuild_l : ∀ (t : ℕ) (ht : t ≤ repeats m i),
          ∃ (Wl : Register (Param (ParamIdx m i spec))) (nl : ℕ) (S_l : ℕ → (Param (ParamIdx m i spec))[X]),
            nl ≤ t * ((k + 1) / 2) ∧
            Reachable (R m i) (MvPolynomial.X .eps) Wq Wl nl ∧
            ∀ (j : ℕ) (hj : j < t),
              S_l j ∈ Wl ∧ (S_l j).natDegree ≤ dOut ∧
              baseVal (S_l j) =
                (∑ a ∈ Finset.range k,
                  if ha : a < k then
                    C (η ^ (R m i - zStart m i (mems[a]'ha) ⟨0, Nat.zero_lt_succ _⟩ j)) *
                    (X : ℝ[X]) ^ (A_y + p a) *
                    baseVal (chainReg m i spec α β (depth m - 6) (mems[a]'ha) ⟨j, lt_of_lt_of_le hj ht⟩)
                  else 0) ∧
              ∀ v : Point (ParamIdx m i spec), v .eps = 0 →
                tangent (S_l j) v =
                  ∑ a ∈ Finset.range k,
                    if ha : a < k then
                      C (η ^ (R m i - zStart m i (mems[a]'ha) ⟨0, Nat.zero_lt_succ _⟩ j)) *
                      (X : ℝ[X]) ^ (A_y + p a) *
                      tangent (finalSide m i spec α β (mems[a]'ha) ⟨j, lt_of_lt_of_le hj ht⟩) v
                    else 0 := by
        intro t ht
        induction t with
        | zero => exact ⟨Wq, 0, fun _ => 0, by simp, .refl Wq, fun _ hj => by omega⟩
        | succ t' ih =>
          obtain ⟨Wa, na, S_prev, hna, hra, hma⟩ := ih (by omega)
          let lcur : Fin (repeats m i) := ⟨t', by omega⟩
          let T : ℕ → (Param (ParamIdx m i spec))[X] := fun a =>
            if ha : a < k then
              C (MvPolynomial.C (η ^ (R m i - zStart m i (mems[a]'ha) ⟨0, Nat.zero_lt_succ _⟩ t'))) *
                finalSide m i spec α β (mems[a]'ha) lcur
            else 0
          have hT_mem : ∀ a < k, T a ∈ Wa := fun a ha => by
            dsimp only [T]; simp only [ha, ↓reduceDIte]
            rw [← smul_eq_C_mul]
            exact Submodule.smul_mem _ _ (hra.le (hrq.le (hrm.le (hVy (hr0.le (finalSide_mem h hN s2 _ _))))))
          have hT_deg : ∀ a < k, (T a).natDegree ≤ capacity m i := fun a ha => by
            dsimp only [T]; simp only [ha, ↓reduceDIte]
            exact (natDegree_C_mul_le _ _).trans (le_of_lt (natDegree_finalSide_lt h hwf hdeg hN hu α β _ _))
          obtain ⟨Wb, Sb, hrb, hSb_mem, hSb_base, hSb_tan, hSb_deg⟩ :=
            reachable_paired_sum (r := R m i) (eps := ParamIdx.eps) A_y (capacity m i) dOut k T p
              hT_mem hT_deg
              (fun a ha => hra.le (hrq.le (hXp a ha)))
              (hra.le (hrq.le hXA))
              (fun a ha => hra.le (hrq.le (hXpair a ha)))
              (fun a ha => hra.le (hrq.le (hXodd a ha)))
              (fun a ha => by have := hp_le a; exact (show A_y + p a + capacity m i ≤ A_y + L_g + capacity m i by omega).trans (le_max_left _ _))
              (le_max_right _ _)
              (fun a ha => by
                have h1 := (hpc (p (2 * a + 1)) (p (2 * a)) (hp_le _) (hp_le _)).1
                have h2 := (hpc (p (2 * a + 1)) (p (2 * a)) (hp_le _) (hp_le _)).2.1
                have h2' := (hpc (p (2 * a)) (p (2 * a + 1)) (hp_le _) (hp_le _)).2.1
                have hcap2 := h.actual_cap2
                omega)
              (fun a ha => by
                have h1 := (hpc (p (2 * a)) 0 (hp_le _) (by omega)).1
                have h2 := (hpc (p (2 * a)) 0 (hp_le _) (by omega)).2.1
                omega)
          refine ⟨Wb, na + (k + 1) / 2, fun j => if j = t' then Sb else S_prev j,
            by rw [Nat.succ_mul]; omega, hra.trans hrb, fun j hj => ?_⟩
          by_cases hjt : j = t'
          · subst hjt
            simp only [↓reduceIte]
            refine ⟨hSb_mem, hSb_deg, ?_, fun v hv => ?_⟩
            · rw [hSb_base]
              refine Finset.sum_congr rfl fun a ha => ?_
              have ha' := Finset.mem_range.mp ha
              dsimp only [T]; simp only [ha', ↓reduceDIte]
              have hbvC : baseVal (C (MvPolynomial.C (η ^ (R m i - zStart m i (mems[a]'ha') ⟨0, Nat.zero_lt_succ _⟩ j))) : (Param (ParamIdx m i spec))[X]) =
                  C (η ^ (R m i - zStart m i (mems[a]'ha') ⟨0, Nat.zero_lt_succ _⟩ j)) := by
                simpa [liftP] using baseVal_liftP (σ := ParamIdx m i spec) (C (η ^ (R m i - zStart m i (mems[a]'ha') ⟨0, Nat.zero_lt_succ _⟩ j)))
              rw [baseVal_mul, hbvC, baseVal_finalSide]; ring
            · rw [hSb_tan v hv]
              refine Finset.sum_congr rfl fun a ha => ?_
              have ha' := Finset.mem_range.mp ha
              dsimp only [T]; simp only [ha', ↓reduceDIte]
              rw [tangent_C_mul]; ring
          · simp only [hjt, ↓reduceIte]
            obtain ⟨hm, hd, hb, ht'⟩ := hma j (by omega)
            exact ⟨hrb.le hm, hd, hb, ht'⟩
      obtain ⟨Wl, nl, S_l, hnl, hrl, hml⟩ := hbuild_l (repeats m i) le_rfl
      have hXrl_Wl : ((X : (Param (ParamIdx m i spec))[X]) ^ L_g) ∈ Wl :=
        hrl.le (hrq.le (hrm.le (hVy hXrl)))
      have hSdeg_H : ∀ j < repeats m i, (S_l j).natDegree + j * L_g ≤ R m i := by
        intro j hj
        have hd := (hml j hj).2.1
        have hjl : j * L_g + L_g ≤ H m i := by
          unfold H
          calc j * L_g + L_g = (j + 1) * L_g := by ring
            _ ≤ repeats m i * L_g := Nat.mul_le_mul_right _ hj
        have hA_le_P : A_y ≤ P_y := min_le_left _ _
        have hcap2 := h.actual_cap2
        have : dOut + j * L_g ≤ R m i := by
          dsimp only [dOut]
          omega
        omega
      obtain ⟨Wh, hrh, hHmem⟩ := reachable_horner (r := R m i) (ε := MvPolynomial.X .eps)
        hXrl_Wl (repeats m i) S_l (fun j hj => (hml j hj).1) hSdeg_H
      set Hsum := ∑ j ∈ Finset.range (repeats m i), S_l j * ((X : (Param (ParamIdx m i spec))[X]) ^ L_g) ^ j
      set Py := (X : (Param (ParamIdx m i spec))[X]) ^ Q_y * Hsum
      have hHsum_deg : Hsum.natDegree ≤ max (A_y + H m i + capacity m i) (2 * capacity m i + H m i) := by
        refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have hd := (hml j hj').2.1
        have hjl : j * L_g + L_g ≤ H m i := by
          unfold H
          calc j * L_g + L_g = (j + 1) * L_g := by ring
            _ ≤ repeats m i * L_g := Nat.mul_le_mul_right _ hj'
        have hpow_d : (((X : (Param (ParamIdx m i spec))[X]) ^ L_g) ^ j).natDegree ≤ j * L_g := by
          rw [← pow_mul, mul_comm]; exact natDegree_X_pow_le _
        refine natDegree_mul_le.trans ((Nat.add_le_add hd hpow_d).trans ?_)
        dsimp only [dOut]; omega
      have hPy_cap : Py.natDegree ≤ R m i := by
        refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow_le Q_y) hHsum_deg).trans ?_)
        have h34 := hpc 0 0 (by omega) (by omega)
        omega
      have hr_tot := (((hrm.trans hrq).trans hrl).trans hrh).trans
        (.single_gate (hrh.le (hrl.le hXQ)) hHmem hPy_cap)
      have hny_le : nm + nq + nl + repeats m i + 1 ≤
          (2 * k + 2) * (2 * depth m + 65) + repeats m i * ((k + 1) / 2) + (repeats m i + 1) := by
        have h1 : nm + nq ≤ (2 * k + 2) * (2 * depth m + 65) := by
          calc nm + nq ≤ (2 * k + 1) * (2 * depth m + 65) + (2 * depth m + 65) := by omega
            _ = (2 * k + 2) * (2 * depth m + 65) := by ring
        omega
      have hcnt : nm + nq + nl + repeats m i + 1 = nm + nq + nl + repeats m i + 1 := rfl
      refine ⟨adjoin Wh Py, nm + nq + nl + repeats m i + 1, Py, hny_le,
        by simpa only [Nat.add_assoc] using hr_tot, new_mem _ _, hPy_cap, ?_, fun v hv => ?_⟩
      · dsimp only [Py, Hsum]
        rw [baseVal_mul, baseVal_X_pow, baseVal_sum, Finset.mul_sum]
        have hrew : ∑ j ∈ Finset.range (repeats m i),
            (X : ℝ[X]) ^ Q_y * baseVal (S_l j * ((X : (Param (ParamIdx m i spec))[X]) ^ L_g) ^ j) =
            ∑ l : Fin (repeats m i),
              ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
                C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
                (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
                baseVal (chainReg m i spec α β (depth m - 6) c l) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [baseVal_mul, (hml l.val l.isLt).2.2.1, baseVal_pow, baseVal_X_pow, ← pow_mul,
              Finset.sum_mul, Finset.mul_sum]
          rw [← sum_range_getElem_eq_sum_filter ((Finset.univ : Finset (Fin (S m))).filter fun c => rowOf m i c (Fin.last (tail m)) = y)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' : a < k := Finset.mem_range.mp ha
          have ha_list : a < ((Finset.univ : Finset (Fin (S m))).filter fun c => rowOf m i c (Fin.last (tail m)) = y).toList.length := ha'
          simp only [ha', ha_list, ↓reduceDIte, p]
          have hrow : rowOf m i (mems[a]'ha') (Fin.last (tail m)) = y := (mem_rowMembers_iff m i y _).mp (List.getElem_mem ha')
          have hz_eq : Q_y + (A_y + localStart m i (mems[a]'ha') (Fin.last (tail m))) + L_g * l.val =
              zStart m i (mems[a]'ha') (Fin.last (tail m)) l.val := by
            unfold zStart; rw [hrow]
            have := hQA; dsimp only [P_y, L_g] at *; linarith
          rw [show (((Finset.univ : Finset (Fin (S m))).filter fun c => rowOf m i c (Fin.last (tail m)) = y).toList[a]'ha_list) = mems[a]'ha' from rfl]
          rw [← hz_eq, pow_add, pow_add]; ring
        rw [hrew, Finset.sum_comm]
      · dsimp only [Py, Hsum]
        have hmap : ∀ e : ℕ, ((X : ℝ[X]) ^ e).map (MvPolynomial.C : ℝ →+* Param (ParamIdx m i spec)) =
            (X : (Param (ParamIdx m i spec))[X]) ^ e := fun e => by simp
        rw [show (X : (Param (ParamIdx m i spec))[X]) ^ Q_y = ((X : ℝ[X]) ^ Q_y).map MvPolynomial.C by simp,
            tangent_fixed_mul _ _, tangent_sum, Finset.mul_sum]
        have hrew : ∑ j ∈ Finset.range (repeats m i),
            (X : ℝ[X]) ^ Q_y * tangent (S_l j * ((X : (Param (ParamIdx m i spec))[X]) ^ L_g) ^ j) v =
            ∑ l : Fin (repeats m i),
              ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
                C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
                (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
                tangent (finalSide m i spec α β c l) v := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← pow_mul, show (X : (Param (ParamIdx m i spec))[X]) ^ (L_g * l.val) =
                ((X : ℝ[X]) ^ (L_g * l.val)).map MvPolynomial.C by simp,
              tangent_mul_fixed _ _, (hml l.val l.isLt).2.2.2 v hv,
              Finset.sum_mul, Finset.mul_sum]
          rw [← sum_range_getElem_eq_sum_filter ((Finset.univ : Finset (Fin (S m))).filter fun c => rowOf m i c (Fin.last (tail m)) = y)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' : a < k := Finset.mem_range.mp ha
          have ha_list : a < ((Finset.univ : Finset (Fin (S m))).filter fun c => rowOf m i c (Fin.last (tail m)) = y).toList.length := ha'
          simp only [ha', ha_list, ↓reduceDIte, p]
          have hrow : rowOf m i (mems[a]'ha') (Fin.last (tail m)) = y := (mem_rowMembers_iff m i y _).mp (List.getElem_mem ha')
          have hz_eq : Q_y + (A_y + localStart m i (mems[a]'ha') (Fin.last (tail m))) + L_g * l.val =
              zStart m i (mems[a]'ha') (Fin.last (tail m)) l.val := by
            unfold zStart; rw [hrow]
            have := hQA; dsimp only [P_y, L_g] at *; linarith
          rw [show (((Finset.univ : Finset (Fin (S m))).filter fun c => rowOf m i c (Fin.last (tail m)) = y).toList[a]'ha_list) = mems[a]'ha' from rfl]
          rw [← hz_eq, pow_add, pow_add]; ring
        rw [hrew, Finset.sum_comm]
  -- Induct over y : 0 .. rows m
  have hind : ∀ t ≤ rows m,
      ∃ (Wt : Register (Param (ParamIdx m i spec))) (nt : ℕ)
        (P : Fin (rows m) → (Param (ParamIdx m i spec))[X]),
        nt ≤ (∑ y ∈ Finset.range t,
          if hy : y < rows m then
            (2 * (rowMembers m i ⟨y, hy⟩).length + 2) * (2 * depth m + 65) +
            repeats m i * (((rowMembers m i ⟨y, hy⟩).length + 1) / 2) + (repeats m i + 1)
          else 0) ∧
        Reachable (R m i) (MvPolynomial.X .eps) W0 Wt nt ∧
        ∀ (y : Fin (rows m)), y.val < t →
          P y ∈ Wt ∧ (P y).natDegree ≤ R m i ∧
          baseVal (P y) =
            ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
              ∑ l : Fin (repeats m i),
                C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
                (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
                baseVal (chainReg m i spec α β (depth m - 6) c l) ∧
          ∀ v : Point (ParamIdx m i spec), v .eps = 0 →
            tangent (P y) v =
              ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
                ∑ l : Fin (repeats m i),
                  C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
                  (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
                  tangent (finalSide m i spec α β c l) v := by
    intro t ht
    induction t with
    | zero => exact ⟨W0, 0, fun _ => 0, by simp, .refl W0, fun _ hy => by omega⟩
    | succ t' ih =>
      obtain ⟨Wa, na, Pprev, hna, hra, hma⟩ := ih (by omega)
      let ycur : Fin (rows m) := ⟨t', by omega⟩
      obtain ⟨Wb, nb, Py, hnb, hrb, hPy_mem, hPy_deg, hPy_base, hPy_tan⟩ := hbuild_one ycur Wa hra.le
      refine ⟨Wb, na + nb, fun y => if y = ycur then Py else Pprev y, ?_, hra.trans hrb, fun y hy => ?_⟩
      · rw [Finset.sum_range_succ]; simp only [show t' < rows m by omega, ↓reduceDIte]
        exact Nat.add_le_add hna hnb
      · by_cases hyy : y = ycur
        · subst hyy; simp only [↓reduceIte]; exact ⟨hPy_mem, hPy_deg, hPy_base, hPy_tan⟩
        · simp only [hyy, ↓reduceIte]
          have hlt' : y.val < t' := by
            have : y.val ≠ t' := fun heq => hyy (Fin.ext heq); omega
          obtain ⟨hm, hd, hb, ht'⟩ := hma y hlt'
          exact ⟨hrb.le hm, hd, hb, ht'⟩
  obtain ⟨Wf, nf, P, hnf, hrf, hmf⟩ := hind (rows m) le_rfl
  have hsum_k : ∑ y : Fin (rows m), (rowMembers m i y).length = S m := sum_rowMembers_length m i
  have hsum_half : ∑ y : Fin (rows m), ((rowMembers m i y).length + 1) / 2 ≤ S m / 2 + rows m := by
    have h1 : ∀ y : Fin (rows m), 2 * (((rowMembers m i y).length + 1) / 2) ≤ (rowMembers m i y).length + 1 :=
      fun y => by omega
    have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (rows m)))) (fun y _ => h1 y)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_k] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega
  have hnf_le : n0 + nf ≤
      (2 * S m + 2 * rows m + 1) * (2 * depth m + 65) +
      repeats m i * (S m / 2 + rows m) + rows m * (repeats m i + 1) := by
    have hrew : (∑ y ∈ Finset.range (rows m),
        if hy : y < rows m then
          (2 * (rowMembers m i ⟨y, hy⟩).length + 2) * (2 * depth m + 65) +
          repeats m i * (((rowMembers m i ⟨y, hy⟩).length + 1) / 2) + (repeats m i + 1)
        else 0) =
        ∑ y : Fin (rows m),
          ((2 * (rowMembers m i y).length + 2) * (2 * depth m + 65) +
           repeats m i * (((rowMembers m i y).length + 1) / 2) + (repeats m i + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun y _ => by simp [y.isLt]
    rw [hrew, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hnf
    have hA : (∑ y : Fin (rows m), (2 * (rowMembers m i y).length + 2)) = 2 * S m + 2 * rows m := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_k]
      simp [mul_comm]
    have hC : (∑ _y : Fin (rows m), (repeats m i + 1)) = rows m * (repeats m i + 1) := by
      simp
    rw [hA, hC] at hnf
    have hB : repeats m i * (∑ y : Fin (rows m), ((rowMembers m i y).length + 1) / 2) ≤
        repeats m i * (S m / 2 + rows m) := Nat.mul_le_mul_left _ hsum_half
    have hmul : (2 * depth m + 65) + (2 * S m + 2 * rows m) * (2 * depth m + 65) =
        (2 * S m + 2 * rows m + 1) * (2 * depth m + 65) := by ring
    omega
  exact ⟨{
    V := Wf
    gates := n0 + nf
    reach := hr0.trans hrf
    gates_le := hnf_le
    rowPoly := P
    rowPoly_mem := fun y => (hmf y y.isLt).1
    rowPoly_deg := fun y => (hmf y y.isLt).2.1
    rowPoly_base := fun y => (hmf y y.isLt).2.2.1
    rowPoly_tan := fun y v hv => (hmf y y.isLt).2.2.2 v hv
  }⟩

/-- Stage 3B data: free group polynomial `freePoly` (`P = 0, L_f = S * U, A_f = 0, Q_f = 0`). -/
structure Stage3BData (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β η : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0)
    (s2 : Stage2Data m i spec α β s0 s1) (s3a : Stage3AData m i spec α β η s0 s1 s2) where
  V : Register (Param (ParamIdx m i spec))
  gates : ℕ
  reach : Reachable (R m i) (MvPolynomial.X .eps) s3a.V V gates
  gates_le : gates ≤
    (2 * S m + 2) * (2 * depth m + 65) + repeats m i * ((S m + 1) / 2) + repeats m i
  freePoly : (Param (ParamIdx m i spec))[X]
  freePoly_mem : freePoly ∈ V
  freePoly_deg : freePoly.natDegree ≤ R m i
  freePoly_base : baseVal freePoly = 0
  freePoly_tan : ∀ v : Point (ParamIdx m i spec), v .eps = 0 →
    tangent freePoly v =
      ∑ l : Fin (repeats m i), ∑ c : Fin (S m),
        C (η ^ (R m i - (l.val * (S m * U m i) + c.val * U m i))) *
        (X : ℝ[X]) ^ (l.val * (S m * U m i) + c.val * U m i) *
        tangent (freeSide m i spec α β c l) v

set_option maxHeartbeats 600000 in
theorem build_stage3B {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (hN : spec.N = N i) (hu : spec.u = u i) (α β η : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0)
    (s2 : Stage2Data m i spec α β s0 s1) (s3a : Stage3AData m i spec α β η s0 s1 s2) :
    Nonempty (Stage3BData m i spec α β η s0 s1 s2 s3a) := by
  have hM_pos : 0 < repeats m i := h.room.starting.1
  have hSU_le_free : S m * U m i ≤ free m i := h.free_LH
  set L_f := S m * U m i
  set k := S m
  let p : ℕ → ℕ := fun j => j * U m i
  have hp_le : ∀ j < k, p j ≤ L_f := fun j hj => Nat.mul_le_mul_right _ (le_of_lt hj)
  have hpc := paired_product_caps (P := 0) (by simpa using h.free_cap1) h.free_cap2 hSU_le_free h.free_capL h.free_capLb
  have hs0_V : s0.V ≤ s3a.V := ((s1.reach.le.trans s2.reach.le).trans s3a.reach.le)
  obtain ⟨W0, n0, hn0, hr0, hXLf⟩ :=
    reachable_monomial_from_stage0 h s0 hs0_V L_f (by have := h.free_capL; omega)
  obtain ⟨Wm, nm, hnm, hrm, hX0, hXp, hXpair, hXodd⟩ :=
    build_group_monomials h s0 (hs0_V.trans hr0.le) 0 (by omega) k p
      (fun j hj => by have := hpc (p j) 0 (hp_le j hj) (by omega); omega)
      (fun j hj => by have := hpc (p (2 * j + 1)) (p (2 * j)) (hp_le _ (by omega)) (hp_le _ (by omega)); omega)
      (fun j hj => by have := hpc (p (2 * j)) 0 (hp_le _ (by omega)) (by omega); omega)
  set dOut := max (L_f + capacity m i) (2 * capacity m i)
  have hbuild_l : ∀ (t : ℕ) (ht : t ≤ repeats m i),
      ∃ (Wl : Register (Param (ParamIdx m i spec))) (nl : ℕ) (S_l : ℕ → (Param (ParamIdx m i spec))[X]),
        nl ≤ t * ((k + 1) / 2) ∧
        Reachable (R m i) (MvPolynomial.X .eps) Wm Wl nl ∧
        ∀ (j : ℕ) (hj : j < t),
          S_l j ∈ Wl ∧ (S_l j).natDegree ≤ dOut ∧ baseVal (S_l j) = 0 ∧
          ∀ v : Point (ParamIdx m i spec), v .eps = 0 →
            tangent (S_l j) v =
              ∑ c : Fin (S m),
                C (η ^ (R m i - (j * L_f + c.val * U m i))) *
                (X : ℝ[X]) ^ (c.val * U m i) *
                tangent (freeSide m i spec α β c ⟨j, lt_of_lt_of_le hj ht⟩) v := by
    intro t ht
    induction t with
    | zero => exact ⟨Wm, 0, fun _ => 0, by simp, .refl Wm, fun _ hj => by omega⟩
    | succ t' ih =>
      obtain ⟨Wa, na, S_prev, hna, hra, hma⟩ := ih (by omega)
      let lcur : Fin (repeats m i) := ⟨t', by omega⟩
      let T : ℕ → (Param (ParamIdx m i spec))[X] := fun a =>
        if ha : a < S m then
          C (MvPolynomial.C (η ^ (R m i - (t' * L_f + a * U m i)))) *
            freeSide m i spec α β ⟨a, ha⟩ lcur
        else 0
      have hT_mem : ∀ a < k, T a ∈ Wa := fun a ha => by
        have ha' : a < S m := ha
        dsimp only [T]; simp only [ha', ↓reduceDIte]
        rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (hra.le (hrm.le (hr0.le (s3a.reach.le (freeSide_mem h hN s2 _ _)))))
      have hT_deg : ∀ a < k, (T a).natDegree ≤ capacity m i := fun a ha => by
        have ha' : a < S m := ha
        dsimp only [T]; simp only [ha', ↓reduceDIte]
        exact (natDegree_C_mul_le _ _).trans (le_of_lt (natDegree_freeSide_lt h hwf hdeg hN hu α β _ _))
      obtain ⟨Wb, Sb, hrb, hSb_mem, hSb_base, hSb_tan, hSb_deg⟩ :=
        reachable_paired_sum (r := R m i) (eps := ParamIdx.eps) 0 (capacity m i) dOut k T p
          hT_mem hT_deg
          (fun a ha => hra.le (hXp a ha))
          (hra.le hX0)
          (fun a ha => hra.le (hXpair a ha))
          (fun a ha => hra.le (hXodd a ha))
          (fun a ha => by have := hp_le a ha; exact (show 0 + p a + capacity m i ≤ L_f + capacity m i by omega).trans (le_max_left _ _))
          (le_max_right _ _)
          (fun a ha => by
            have h1 := (hpc (p (2 * a + 1)) (p (2 * a)) (hp_le _ (by omega)) (hp_le _ (by omega))).1
            have h2 := (hpc (p (2 * a + 1)) (p (2 * a)) (hp_le _ (by omega)) (hp_le _ (by omega))).2.1
            have h2' := (hpc (p (2 * a)) (p (2 * a + 1)) (hp_le _ (by omega)) (hp_le _ (by omega))).2.1
            have hcap2 := h.free_cap2
            omega)
          (fun a ha => by
            have h1 := (hpc (p (2 * a)) 0 (hp_le _ (by omega)) (by omega)).1
            have h2 := (hpc (p (2 * a)) 0 (hp_le _ (by omega)) (by omega)).2.1
            omega)
      refine ⟨Wb, na + (k + 1) / 2, fun j => if j = t' then Sb else S_prev j,
        by rw [Nat.succ_mul]; omega, hra.trans hrb, fun j hj => ?_⟩
      by_cases hjt : j = t'
      · subst hjt
        simp only [↓reduceIte]
        refine ⟨hSb_mem, hSb_deg, ?_, fun v hv => ?_⟩
        · rw [hSb_base]
          refine Finset.sum_eq_zero fun a ha => ?_
          have ha' : a < S m := Finset.mem_range.mp ha
          dsimp only [T]; simp only [ha', ↓reduceDIte, baseVal_mul, baseVal_freeSide, mul_zero]
        · rw [hSb_tan v hv, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [T, p]; rw [dite_eq_left c.isLt, show C (MvPolynomial.C (η ^ (R m i - (j * L_f + c.val * U m i)))) = (C (η ^ (R m i - (j * L_f + c.val * U m i))) : ℝ[X]).map MvPolynomial.C by rw [Polynomial.map_C], tangent_fixed_mul]
          ring
      · simp only [hjt, ↓reduceIte]
        obtain ⟨hm, hd, hb, ht'⟩ := hma j (by omega)
        exact ⟨hrb.le hm, hd, hb, ht'⟩
  obtain ⟨Wl, nl, S_l, hnl, hrl, hml⟩ := hbuild_l (repeats m i) le_rfl
  have hXLf_Wl : ((X : (Param (ParamIdx m i spec))[X]) ^ L_f) ∈ Wl := hrl.le (hrm.le hXLf)
  have hSdeg_free : ∀ j < repeats m i, (S_l j).natDegree + j * L_f ≤ R m i := by
    intro j hj
    have hd := (hml j hj).2.1
    have hjl : j * L_f + L_f ≤ free m i := by
      -- Actually j * L_f ≤ (M-1) * L_f ≤ free? Check Setup: we have S*U ≤ free and M*S*U = A*U = free!
      have hfree_eq : repeats m i * L_f = free m i := by
        dsimp only [L_f]; unfold free A; ring
      calc j * L_f + L_f = (j + 1) * L_f := by ring
        _ ≤ repeats m i * L_f := Nat.mul_le_mul_right _ hj
        _ = free m i := hfree_eq
    have h1 := h.free_cap1; have h2 := h.free_cap2
    dsimp only [dOut] at hd
    omega
  obtain ⟨Wh, hrh, hHmem⟩ := reachable_horner (r := R m i) (ε := MvPolynomial.X .eps)
    hXLf_Wl (repeats m i) S_l (fun j hj => (hml j hj).1) hSdeg_free
  set Fsum := ∑ j ∈ Finset.range (repeats m i), S_l j * ((X : (Param (ParamIdx m i spec))[X]) ^ L_f) ^ j
  have hFdeg : Fsum.natDegree ≤ R m i := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hpow_d : (((X : (Param (ParamIdx m i spec))[X]) ^ L_f) ^ j).natDegree ≤ j * L_f := by
      rw [← pow_mul, mul_comm]; exact natDegree_X_pow_le _
    exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl hpow_d).trans (hSdeg_free j hj'))
  have hg_le : n0 + nm + nl + repeats m i ≤
      (2 * S m + 2) * (2 * depth m + 65) + repeats m i * ((S m + 1) / 2) + repeats m i := by
    dsimp only [k] at hnm hnl
    have h1 : n0 + nm ≤ (2 * S m + 2) * (2 * depth m + 65) := by
      calc n0 + nm ≤ (2 * depth m + 65) + (2 * S m + 1) * (2 * depth m + 65) := by omega
        _ = (2 * S m + 2) * (2 * depth m + 65) := by ring
    omega
  exact ⟨{
    V := Wh
    gates := n0 + nm + nl + repeats m i
    reach := ((hr0.trans hrm).trans hrl).trans hrh
    gates_le := hg_le
    freePoly := Fsum
    freePoly_mem := hHmem
    freePoly_deg := hFdeg
    freePoly_base := by
      dsimp only [Fsum]; rw [baseVal_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hb0 := (hml j (Finset.mem_range.mp hj)).2.2.1
      rw [baseVal_mul, show baseVal (S_l j) = 0 from hb0, zero_mul]
    freePoly_tan := fun v hv => by
      dsimp only [Fsum]; rw [tangent_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ => ?_
      have ht0 := (hml l.val l.isLt).2.2.2 v hv
      have hpow : (X : (Param (ParamIdx m i spec))[X]) ^ (L_f * l.val) =
          ((X : ℝ[X]) ^ (L_f * l.val)).map MvPolynomial.C := by
        rw [Polynomial.map_pow, Polynomial.map_X]
      rw [← pow_mul, mul_comm (S_l l.val), hpow, tangent_fixed_mul _ _, ht0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show l.val * L_f + c.val * U m i = c.val * U m i + L_f * l.val by ring, pow_add]
      ring
  }⟩

/-! ## Section 5: Stage 4A (Base Subtraction) -/

/-- Stage 4A data: a fixed polynomial `baseSub` canceling `∑ y, baseVal (rowPoly y)`. -/
structure Stage4AData (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β η : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0)
    (s2 : Stage2Data m i spec α β s0 s1) (s3a : Stage3AData m i spec α β η s0 s1 s2)
    (s3b : Stage3BData m i spec α β η s0 s1 s2 s3a) where
  V : Register (Param (ParamIdx m i spec))
  gates : ℕ
  reach : Reachable (R m i) (MvPolynomial.X .eps) s3b.V V gates
  gates_le : gates ≤
    (2 * depth m + 1) * (6 * depth m + 193) + 64 +
    S m * (2 * depth m + 65 + 2 * (2 * depth m + 1)) +
    S m * tail m * (4 * depth m + 134) + 1
  baseSub : (Param (ParamIdx m i spec))[X]
  baseSub_mem : baseSub ∈ V
  baseSub_deg : baseSub.natDegree ≤ R m i
  baseSub_const : ∃ b : ℝ[X], baseSub = liftP b
  baseSub_base : baseVal baseSub = ∑ y : Fin (rows m), baseVal (s3a.rowPoly y)

set_option maxHeartbeats 1200000 in
theorem build_stage4A {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (α β η : ℝ) (hη : η ≠ 0)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0)
    (s2 : Stage2Data m i spec α β s0 s1) (s3a : Stage3AData m i spec α β η s0 s1 s2)
    (s3b : Stage3BData m i spec α β η s0 s1 s2 s3a) :
    Nonempty (Stage4AData m i spec α β η s0 s1 s2 s3a s3b) := by
  have hM_pos : 0 < repeats m i := h.room.starting.1
  have hdl := h.room.depth_lower
  have hs0_V : s0.V ≤ s3b.V := (s1.reach.le.trans s2.reach.le).trans (s3a.reach.le.trans s3b.reach.le)
  set D := 12 + 2 * (depth m - 6 - tail m)
  have hD_le : D ≤ 2 * depth m := by dsimp only [D]; omega
  set L := rowLength m i
  have hM_L1_le_R : repeats m i * (L + 1) ≤ R m i := by
    have h1 : repeats m i * L = H m i := rfl
    have h2 : H m i + repeats m i ≤ R m i := by
      have hrl_pos : 1 ≤ L := by
        unfold L rowLength
        have hn7_pos : 0 < n₇ m i := Nat.mul_pos (by fin_cases i <;> decide) h.room.starting.2.1
        unfold W; omega
      have hrows_pos : 1 ≤ rows m := pow_pos (q_pos m) 3
      have hH_le : H m i ≤ rows m * H m i := by simpa using Nat.mul_le_mul_right (H m i) hrows_pos
      have := h.baseSub_le; omega
    calc repeats m i * (L + 1) = repeats m i * L + repeats m i := by ring
      _ = H m i + repeats m i := by rw [h1]
      _ ≤ R m i := h2
  -- Step 1: Build X^(L + 1) in 1 gate from X^L and X (both reachable in 0 or ≤ 2*depth+65)
  obtain ⟨W0, n0, hn0, hr0, hXL1⟩ :=
    reachable_monomial_from_stage0 h s0 hs0_V (L + 1) (by
      calc L + 1 = 1 * (L + 1) := by ring
        _ ≤ repeats m i * (L + 1) := Nat.mul_le_mul_right _ hM_pos
        _ ≤ R m i := hM_L1_le_R)
  have hlogM_le : Nat.log 2 (repeats m i) ≤ 2 * depth m + 64 := by
    have hM_le_R : repeats m i ≤ R m i := by
      have := Nat.mul_le_mul_left (repeats m i) (show 1 ≤ L + 1 by omega)
      omega
    have := Nat.log_mono_right hM_le_R (b := 2)
    have hlogR : Nat.log 2 (R m i) < 2 * depth m + 64 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by have := h.free_cap1; omega)).mpr h.deg_pow2
    omega
  -- Step 2: Build geometric sums G_j = ∑_{l < M} (C (2^j * η⁻¹^L) * X^(L+1))^l for j ≤ D
  let geomU (j : ℕ) : (Param (ParamIdx m i spec))[X] :=
    C (MvPolynomial.C ((2 : ℝ) ^ j * η⁻¹ ^ L)) * (X : (Param (ParamIdx m i spec))[X]) ^ (L + 1)
  let geomSum (j : ℕ) : (Param (ParamIdx m i spec))[X] :=
    ∑ l ∈ Finset.range (repeats m i), (geomU j) ^ l
  have hbuild_G : ∀ t ≤ D + 1,
      ∃ (Wg : Register (Param (ParamIdx m i spec))) (ng : ℕ),
        ng ≤ t * (3 * (2 * depth m + 64)) ∧
        Reachable (R m i) (MvPolynomial.X .eps) W0 Wg ng ∧
        ∀ j < t, geomSum j ∈ Wg := by
    intro t ht
    induction t with
    | zero => exact ⟨W0, 0, by simp, .refl W0, fun _ hj => by omega⟩
    | succ t' ih =>
      obtain ⟨Wa, na, hna, hra, hma⟩ := ih (by omega)
      have hu_mem : geomU t' ∈ Wa := by
        dsimp only [geomU]; rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (hra.le hXL1)
      have hu_deg : repeats m i * (geomU t').natDegree ≤ R m i := by
        have h1 : (geomU t').natDegree ≤ L + 1 :=
          (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
        exact (Nat.mul_le_mul_left _ h1).trans hM_L1_le_R
      obtain ⟨Wb, nb, hnb, hrb, _, hGmem⟩ :=
        reachable_geometric_sum (r := R m i) (ε := MvPolynomial.X .eps)
          (hra.le (hr0.le (hs0_V s0.one_mem))) hu_mem (repeats m i) hM_pos hu_deg
      refine ⟨Wb, na + nb, by rw [Nat.succ_mul]; omega, hra.trans hrb, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · exact hGmem
      · exact hrb.le (hma j hlt)
  obtain ⟨Wg, ng, hng, hrg, hG_mem⟩ := hbuild_G (D + 1) le_rfl
  have hG_deg : ∀ j, (geomSum j).natDegree ≤ (repeats m i - 1) * (L + 1) := by
    intro j
    refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    have hu_d : (geomU j).natDegree ≤ L + 1 := (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
    exact natDegree_pow_le.trans (by
      calc l * (geomU j).natDegree ≤ (repeats m i - 1) * (L + 1) :=
          Nat.mul_le_mul (Nat.le_sub_one_of_lt hl') hu_d)
  have hG_base : ∀ j, geomSum j =
      liftP (∑ l : Fin (repeats m i),
        C (((2 : ℝ) ^ l.val) ^ j * (η⁻¹ ^ L) ^ l.val) * (X : ℝ[X]) ^ (l.val * (L + 1))) := by
    intro j
    dsimp only [geomSum, geomU, liftP]
    rw [Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hbase : (C (MvPolynomial.C ((2 : ℝ) ^ j * η⁻¹ ^ L)) : (Param (ParamIdx m i spec))[X]) * X ^ (L + 1) =
        ((C ((2 : ℝ) ^ j * η⁻¹ ^ L) : ℝ[X]) * X ^ (L + 1)).map MvPolynomial.C := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rw [hbase, ← Polynomial.map_pow]
    congr 1
    rw [mul_pow, ← map_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [← pow_mul (X : ℝ[X]) (L + 1) l.val, mul_comm (L + 1) l.val]
    congr 1; congr 1; congr 1
    rw [← pow_mul, mul_comm]
  -- Step 3: Long-layer base cancellation for each c : Fin (S m)
  have hlong_form : ∀ c : Fin (S m),
      BasePolyForm (repeats m i) D (W m i)
        (fun l => baseVal (chainReg m i spec α β (depth m - 6 - tail m) c l)) := fun c =>
    (baseVal_chainReg_long_form h hwf hdeg α β c (depth m - 6 - tail m) le_rfl).weaken le_rfl
      (long_base_bound_le_W h)
  have hbuild_long : ∀ (t : ℕ) (ht : t ≤ S m),
      ∃ (Wl : Register (Param (ParamIdx m i spec))) (nl : ℕ) (Lsum : (Param (ParamIdx m i spec))[X]),
        nl ≤ t * (2 * depth m + 65 + 2 * (D + 1)) ∧
        Reachable (R m i) (MvPolynomial.X .eps) Wg Wl nl ∧
        Lsum ∈ Wl ∧ Lsum.natDegree ≤ R m i ∧
        (∃ b : ℝ[X], Lsum = liftP b) ∧
        baseVal Lsum =
          ∑ c ∈ Finset.range t,
            if hc : c < S m then
              ∑ l : Fin (repeats m i),
                C (η ^ (R m i - zStart m i ⟨c, hc⟩ ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
                (X : ℝ[X]) ^ (zStart m i ⟨c, hc⟩ ⟨0, Nat.zero_lt_succ _⟩ l.val) *
                baseVal (chainReg m i spec α β (depth m - 6 - tail m) ⟨c, hc⟩ l)
            else 0 := by
    intro t ht
    induction t with
    | zero => exact ⟨Wg, 0, 0, by simp, .refl Wg, Submodule.zero_mem _, by simp, ⟨0, by simp [liftP]⟩, by simp [baseVal]⟩
    | succ t' ih =>
      obtain ⟨Wa, na, Lprev, hna, hra, hLmem, hLdeg, ⟨bprev, hbprev⟩, hLbase⟩ := ih (by omega)
      let c : Fin (S m) := ⟨t', by omega⟩
      obtain ⟨P, hPdeg, hPf⟩ := hlong_form c
      set z0 := zStart m i c ⟨0, Nat.zero_lt_succ _⟩ 0
      have hz0_le : z0 ≤ free m i + rows m * H m i :=
        zStart_le_free_add_rowsH h c ⟨0, Nat.zero_lt_succ _⟩ ⟨0, hM_pos⟩
      obtain ⟨Wb, nb, hnb, hrb, hXz0⟩ :=
        reachable_monomial_from_stage0 h s0 (hs0_V.trans ((hr0.trans hrg).trans hra).le) z0
          (by have := h.baseSub_le; omega)
      have hterm_build : ∀ u ≤ D + 1,
          ∃ (Wu : Register (Param (ParamIdx m i spec))) (nu : ℕ) (Tsum : (Param (ParamIdx m i spec))[X]),
            nu ≤ 2 * u ∧
            Reachable (R m i) (MvPolynomial.X .eps) Wb Wu nu ∧
            Tsum ∈ Wu ∧ Tsum.natDegree ≤ R m i ∧
            (∃ b : ℝ[X], Tsum = liftP b) ∧
            baseVal Tsum =
              ∑ j ∈ Finset.range u,
                C (η ^ (R m i - z0)) * (X : ℝ[X]) ^ z0 * compXpow (P j) (repeats m i) *
                ∑ l : Fin (repeats m i),
                  C (((2 : ℝ) ^ l.val) ^ j * (η⁻¹ ^ L) ^ l.val) * (X : ℝ[X]) ^ (l.val * (L + 1)) := by
        intro u hu
        induction u with
        | zero => exact ⟨Wb, 0, 0, by simp, .refl Wb, Submodule.zero_mem _, by simp, ⟨0, by simp [liftP]⟩, by simp [baseVal]⟩
        | succ u' ihu =>
          obtain ⟨Wc, nc, Tprev, hnc, hrc, hTmem, hTdeg, ⟨bt, hbt⟩, hTbase⟩ := ihu (by omega)
          have hP_d : (compXpow (P u') (repeats m i)).natDegree ≤ W m i := by
            rcases hPdeg u' (by omega) with hlt | hz
            · exact (natDegree_compXpow_le _ _).trans (le_of_lt hlt)
            · simp [hz, compXpow]
          have hP_mem : liftP (σ := ParamIdx m i spec) (compXpow (P u') (repeats m i)) ∈ Wc :=
            liftP_compXpow_mem (fun j hj => hrc.le (hrb.le (hra.le (hrg.le (hr0.le (hs0_V (s0.ZM_mem j hj))))))) (by
              rcases hPdeg u' (by omega) with hlt | hz
              · exact (Nat.le_div_iff_mul_le hM_pos).mpr (le_of_lt hlt)
              · simp [hz])
          have hXz0_c : ((X : (Param (ParamIdx m i spec))[X]) ^ z0) ∈ Wc := hrc.le hXz0
          have hG_c : geomSum u' ∈ Wc := hrc.le (hrb.le (hra.le (hG_mem u' (by omega))))
          have hcap1 : ((X : (Param (ParamIdx m i spec))[X]) ^ z0 *
              liftP (σ := ParamIdx m i spec) (compXpow (P u') (repeats m i))).natDegree ≤ R m i := by
            refine natDegree_mul_le.trans ?_
            have hd1 : ((X : (Param (ParamIdx m i spec))[X]) ^ z0).natDegree ≤ z0 := natDegree_X_pow_le _
            have hd2 : (liftP (σ := ParamIdx m i spec) (compXpow (P u') (repeats m i))).natDegree ≤ W m i :=
              (natDegree_liftP_le _).trans hP_d
            have := h.baseSub_le
            omega
          set term1 := (X : (Param (ParamIdx m i spec))[X]) ^ z0 *
            liftP (σ := ParamIdx m i spec) (compXpow (P u') (repeats m i))
          set term2 := term1 * geomSum u'
          have hcap2 : term2.natDegree ≤ R m i := by
            refine natDegree_mul_le.trans ?_
            have hd1 : term1.natDegree ≤ z0 + W m i :=
              natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ((natDegree_liftP_le _).trans hP_d))
            have hd2 : (geomSum u').natDegree ≤ (repeats m i - 1) * (L + 1) := hG_deg u'
            have hz0_M : z0 + (repeats m i - 1) * L ≤ free m i + rows m * H m i :=
              zStart_add_mul_rl_le h c ⟨0, Nat.zero_lt_succ _⟩ (repeats m i - 1) (by omega)
            have hexp : (repeats m i - 1) * (L + 1) = (repeats m i - 1) * L + (repeats m i - 1) := by ring
            have := h.baseSub_le
            omega
          set Wc1 := adjoin Wc term1
          set Wc2 := adjoin Wc1 term2
          have hr_step : Reachable (R m i) (MvPolynomial.X .eps) Wb Wc2 (nc + 2) := by
            rw [show nc + 2 = nc + 1 + 1 by omega]
            exact (hrc.trans (.single_gate hXz0_c hP_mem hcap1)).trans
              (.single_gate (new_mem _ _) (old_mem hG_c) hcap2)
          set ccoef := η ^ (R m i - z0)
          set newT := Tprev + C (MvPolynomial.C ccoef) * term2
          have hnewT_mem : newT ∈ Wc2 := by
            dsimp only [newT]; refine Submodule.add_mem _ (old_mem (old_mem hTmem)) ?_
            rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (new_mem _ _)
          have hnewT_deg : newT.natDegree ≤ R m i :=
            (natDegree_add_le _ _).trans (max_le hTdeg ((natDegree_C_mul_le _ _).trans hcap2))
          have hnewT_const : ∃ b : ℝ[X], newT = liftP b := by
            obtain ⟨bg, hbg⟩ : ∃ bg : ℝ[X], geomSum u' = liftP bg := ⟨_, hG_base u'⟩
            refine ⟨bt + C ccoef * ((X : ℝ[X]) ^ z0 * compXpow (P u') (repeats m i) * bg), ?_⟩
            dsimp only [newT, term2, term1]
            rw [hbt, hbg]; simp [liftP]
          refine ⟨Wc2, nc + 2, newT, by omega, hr_step, hnewT_mem, hnewT_deg, hnewT_const, ?_⟩
          dsimp only [newT, term2, term1]
          rw [baseVal_add, hTbase, Finset.sum_range_succ, baseVal_mul,
              show baseVal (C (MvPolynomial.C ccoef) : (Param (ParamIdx m i spec))[X]) = C ccoef by
                simpa [liftP] using baseVal_liftP (σ := ParamIdx m i spec) (C ccoef),
              baseVal_mul, baseVal_mul, baseVal_X_pow, baseVal_liftP, hG_base u', baseVal_liftP]
          ring
      obtain ⟨Wu, nu, Tsum, hnu, hru, hTmem, hTdeg, ⟨bt, hbt⟩, hTbase⟩ := hterm_build (D + 1) le_rfl
      have hTbase_eq : baseVal Tsum =
          ∑ l : Fin (repeats m i),
            C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
            (X : ℝ[X]) ^ (zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val) *
            baseVal (chainReg m i spec α β (depth m - 6 - tail m) c l) := by
        rw [hTbase]
        have hstep1 : ∀ j,
            C (η ^ (R m i - z0)) * (X : ℝ[X]) ^ z0 * compXpow (P j) (repeats m i) *
              (∑ l : Fin (repeats m i),
                C (((2 : ℝ) ^ l.val) ^ j * (η⁻¹ ^ L) ^ l.val) * (X : ℝ[X]) ^ (l.val * (L + 1))) =
            ∑ l : Fin (repeats m i),
              C (η ^ (R m i - z0) * (η⁻¹ ^ L) ^ l.val) * (X : ℝ[X]) ^ (z0 + l.val * L) *
              ((X : ℝ[X]) ^ l.val * (C (((2 : ℝ) ^ l.val) ^ j) * compXpow (P j) (repeats m i))) := by
          intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [show l.val * (L + 1) = l.val * L + l.val by ring, pow_add, pow_add, map_mul, map_mul]
          ring
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hPf_l : (X : ℝ[X]) ^ l.val *
            ∑ i_1 ∈ Finset.range (D + 1), C (((2 : ℝ) ^ l.val) ^ i_1) * compXpow (P i_1) (repeats m i) =
            baseVal (chainReg m i spec α β (depth m - 6 - tail m) c l) := (hPf l).symm
        rw [hPf_l, ← zStart_mul_eta_eq h hη c l, ← zStart_shift_l m i c ⟨0, Nat.zero_lt_succ _⟩ l.val]
      refine ⟨Wu, na + nb + nu, Lprev + Tsum, by rw [Nat.succ_mul]; omega, (hra.trans hrb).trans hru,
        Submodule.add_mem _ (hru.le (hrb.le hLmem)) hTmem,
        (natDegree_add_le _ _).trans (max_le hLdeg hTdeg),
        ⟨bprev + bt, by rw [hbprev, hbt]; simp [liftP]⟩, ?_⟩
      rw [baseVal_add, hLbase, Finset.sum_range_succ, hTbase_eq]
      simp only [show t' < S m by omega, ↓reduceDIte]
      rfl
  obtain ⟨Wl, nl, Lsum, hnl, hrl, hLmem, hLdeg, ⟨bL, hbL⟩, hLbase⟩ := hbuild_long (S m) le_rfl
  -- Step 4: Short-layer telescoping base cancellation for each c : Fin (S m) and step : Fin (tail m)
  have hbuild_short : ∀ (t : ℕ) (ht : t ≤ S m),
      ∃ (Ws : Register (Param (ParamIdx m i spec))) (ns : ℕ) (Ssum : (Param (ParamIdx m i spec))[X]),
        ns ≤ t * tail m * (4 * depth m + 134) ∧
        Reachable (R m i) (MvPolynomial.X .eps) Wl Ws ns ∧
        Ssum ∈ Ws ∧ Ssum.natDegree ≤ R m i ∧
        (∃ b : ℝ[X], Ssum = liftP b) ∧
        baseVal Ssum =
          ∑ c ∈ Finset.range t,
            if hc : c < S m then
              ∑ l : Fin (repeats m i), ∑ step : Fin (tail m),
                C (η ^ (R m i - zStart m i ⟨c, hc⟩ ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
                (X : ℝ[X]) ^ (zStart m i ⟨c, hc⟩ step.succ l.val) *
                layerD m i α β ((depth m - 6 - tail m) + step.val) ⟨c, hc⟩ l.val * (X : ℝ[X]) ^ l.val
            else 0 := by
    intro t ht
    induction t with
    | zero => exact ⟨Wl, 0, 0, by simp, .refl Wl, Submodule.zero_mem _, by simp, ⟨0, by simp [liftP]⟩, by simp [baseVal]⟩
    | succ t' ih =>
      obtain ⟨Wa, na, Sprev, hna, hra, hSmem, hSdeg, ⟨bs, hbs⟩, hSbase⟩ := ih (by omega)
      let c : Fin (S m) := ⟨t', by omega⟩
      have hstep_ind : ∀ (u : ℕ) (hu : u ≤ tail m),
          ∃ (Wu : Register (Param (ParamIdx m i spec))) (nu : ℕ) (Usum : (Param (ParamIdx m i spec))[X]),
            nu ≤ u * (4 * depth m + 134) ∧
            Reachable (R m i) (MvPolynomial.X .eps) Wa Wu nu ∧
            Usum ∈ Wu ∧ Usum.natDegree ≤ R m i ∧
            (∃ b : ℝ[X], Usum = liftP b) ∧
            baseVal Usum =
              ∑ step ∈ Finset.range u,
                if hs : step < tail m then
                  ∑ l : Fin (repeats m i),
                    C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
                    (X : ℝ[X]) ^ (zStart m i c ⟨step + 1, Nat.succ_lt_succ hs⟩ l.val) *
                    layerD m i α β ((depth m - 6 - tail m) + step) c l.val * (X : ℝ[X]) ^ l.val
                else 0 := by
        intro u hu
        induction u with
        | zero => exact ⟨Wa, 0, 0, by simp, .refl Wa, Submodule.zero_mem _, by simp, ⟨0, by simp [liftP]⟩, by simp [baseVal]⟩
        | succ u' ihu =>
          obtain ⟨Wb, nb, Uprev, hnb, hrb, hUmem, hUdeg, ⟨bu, hbu⟩, hUbase⟩ := ihu (by omega)
          have hu' : u' < tail m := by omega
          let st : Fin (tail m) := ⟨u', hu'⟩
          set k := (depth m - 6 - tail m) + u'
          have hnotlong : ¬ k < depth m - 6 - tail m := by dsimp only [k]; omega
          have hb_le_cap : bCap m i (6 + k) ≤ capacity m i := by
            have := bCap_mono m i (show 6 + k ≤ depth m by omega)
            simpa [bCap_depth] using this
          have hle_W : ∀ x, x ≤ nAt m i (7 + k + 1) → x ≤ W m i := fun x hx => by
            have h1 : nAt m i (7 + k + 1) ≤ U m i := by
              rw [← nAt_depth_succ m i (by omega)]
              unfold nAt; apply Nat.add_le_add_left; exact Nat.mul_le_mul_right _ (by omega)
            exact hx.trans (h1.trans (U_le_W h))
          set e1 := zStart m i c st.succ 0 + (nAt m i (7 + k) + c.val * repeats m i)
          set e2 := zStart m i c st.succ 0 + nAt m i (7 + k + 1)
          have he1_W : nAt m i (7 + k) + c.val * repeats m i ≤ W m i :=
            hle_W _ (by have := nAt_succ m i (s := 7 + k) (by omega); have := Nat.mul_le_mul_right (repeats m i) (le_of_lt c.isLt); unfold A at *; omega)
          have he2_W : nAt m i (7 + k + 1) ≤ W m i := hle_W _ le_rfl
          have hz_le : zStart m i c st.succ 0 ≤ free m i + rows m * H m i :=
            zStart_le_free_add_rowsH h c st.succ ⟨0, hM_pos⟩
          have hz_M : zStart m i c st.succ 0 + (repeats m i - 1) * L ≤ free m i + rows m * H m i :=
            zStart_add_mul_rl_le h c st.succ (repeats m i - 1) (by omega)
          obtain ⟨W1, m1, hm1, hr1, hXe1⟩ :=
            reachable_monomial_from_stage0 h s0 (hs0_V.trans (((hr0.trans hrg).trans hrl).trans (hra.trans hrb)).le)
              e1 (by have := h.baseSub_le; omega)
          obtain ⟨W2, m2, hm2, hr2, hXe2⟩ :=
            reachable_monomial_from_stage0 h s0 (hs0_V.trans ((((hr0.trans hrg).trans hrl).trans (hra.trans hrb)).trans hr1).le)
              e2 (by have := h.baseSub_le; omega)
          have hG0_2 : geomSum 0 ∈ W2 := hr2.le (hr1.le (hrb.le (hra.le (hrl.le (hG_mem 0 (by omega))))))
          have hG1_2 : geomSum 1 ∈ W2 := hr2.le (hr1.le (hrb.le (hra.le (hrl.le (hG_mem 1 (by omega))))))
          set G_theta := C (MvPolynomial.C β) * geomSum 0 + C (MvPolynomial.C α) * geomSum 1
          set G_one_sub := C (MvPolynomial.C (1 - β)) * geomSum 0 + C (MvPolynomial.C (-α)) * geomSum 1
          have hGt_mem : G_theta ∈ W2 :=
            Submodule.add_mem _
              (by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hG0_2)
              (by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hG1_2)
          have hGos_mem : G_one_sub ∈ W2 :=
            Submodule.add_mem _
              (by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hG0_2)
              (by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hG1_2)
          have hGt_deg : G_theta.natDegree ≤ (repeats m i - 1) * (L + 1) :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hG_deg 0)) ((natDegree_C_mul_le _ _).trans (hG_deg 1)))
          have hGos_deg : G_one_sub.natDegree ≤ (repeats m i - 1) * (L + 1) :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hG_deg 0)) ((natDegree_C_mul_le _ _).trans (hG_deg 1)))
          set p1 := (X : (Param (ParamIdx m i spec))[X]) ^ e1 * G_theta
          set p2 := (X : (Param (ParamIdx m i spec))[X]) ^ e2 * G_one_sub
          have hcap1 : p1.natDegree ≤ R m i := by
            refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow_le _) hGt_deg).trans ?_)
            have hexp : (repeats m i - 1) * (L + 1) = (repeats m i - 1) * L + (repeats m i - 1) := by ring
            have := h.baseSub_le; omega
          have hcap2 : p2.natDegree ≤ R m i := by
            refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow_le _) hGos_deg).trans ?_)
            have hexp : (repeats m i - 1) * (L + 1) = (repeats m i - 1) * L + (repeats m i - 1) := by ring
            have := h.baseSub_le; omega
          set W3 := adjoin (adjoin W2 p1) p2
          have hr123 : Reachable (R m i) (MvPolynomial.X .eps) Wb W3 (m1 + m2 + 2) := by
            rw [show m1 + m2 + 2 = m1 + m2 + 1 + 1 by omega]
            exact ((hr1.trans hr2).trans (.single_gate (hr2.le hXe1) hGt_mem hcap1)).trans
              (.single_gate (old_mem hXe2) (old_mem hGos_mem) hcap2)
          set z0 := zStart m i c ⟨0, Nat.zero_lt_succ _⟩ 0
          set newU := Uprev + C (MvPolynomial.C (η ^ (R m i - z0))) * (p1 + p2)
          have hnewU_mem : newU ∈ W3 := by
            refine Submodule.add_mem _ (old_mem (old_mem (hr2.le (hr1.le hUmem)))) ?_
            rw [← smul_eq_C_mul]
            exact Submodule.smul_mem _ _ (Submodule.add_mem _ (old_mem (new_mem _ _)) (new_mem _ _))
          have hnewU_deg : newU.natDegree ≤ R m i :=
            (natDegree_add_le _ _).trans (max_le hUdeg ((natDegree_C_mul_le _ _).trans
              ((natDegree_add_le _ _).trans (max_le hcap1 hcap2))))
          have hnewU_const : ∃ b : ℝ[X], newU = liftP b := by
            obtain ⟨bg0, hbg0⟩ : ∃ bg : ℝ[X], geomSum 0 = liftP bg := ⟨_, hG_base 0⟩
            obtain ⟨bg1, hbg1⟩ : ∃ bg : ℝ[X], geomSum 1 = liftP bg := ⟨_, hG_base 1⟩
            refine ⟨bu + C (η ^ (R m i - z0)) *
              ((X : ℝ[X]) ^ e1 * (C β * bg0 + C α * bg1) +
               (X : ℝ[X]) ^ e2 * (C (1 - β) * bg0 + C (-α) * bg1)), ?_⟩
            dsimp only [newU, p1, p2, G_theta, G_one_sub]
            rw [hbu, hbg0, hbg1]; simp [liftP, Polynomial.map_C]; left; ring
          refine ⟨W3, nb + (m1 + m2 + 2), newU, by rw [Nat.succ_mul]; linarith, hrb.trans hr123,
            hnewU_mem, hnewU_deg, hnewU_const, ?_⟩
          dsimp only [newU, p1, p2, G_theta, G_one_sub]
          have hbvC : ∀ r : ℝ, baseVal (C (MvPolynomial.C r) : (Param (ParamIdx m i spec))[X]) = C r := fun r => by
            simpa [liftP] using baseVal_liftP (σ := ParamIdx m i spec) (C r)
          rw [baseVal_add, hUbase, Finset.sum_range_succ, baseVal_mul, hbvC,
              baseVal_add, baseVal_mul, baseVal_mul, baseVal_X_pow, baseVal_X_pow,
              baseVal_add, baseVal_add, baseVal_mul, baseVal_mul, baseVal_mul, baseVal_mul,
              hbvC, hbvC, hbvC, hbvC,
              hG_base 0, hG_base 1, baseVal_liftP, baseVal_liftP]
          simp only [hu', ↓reduceDIte]
          congr 1
          have hmerge1 : C (η ^ (R m i - z0)) *
              ((X : ℝ[X]) ^ e1 *
                (C β * ∑ x : Fin (repeats m i), C (((2 : ℝ) ^ x.val) ^ 0 * (η⁻¹ ^ L) ^ x.val) * (X : ℝ[X]) ^ (x.val * (L + 1)) +
                 C α * ∑ x : Fin (repeats m i), C (((2 : ℝ) ^ x.val) ^ 1 * (η⁻¹ ^ L) ^ x.val) * (X : ℝ[X]) ^ (x.val * (L + 1)))) =
              ∑ l : Fin (repeats m i), C (η ^ (R m i - z0) * (η⁻¹ ^ L) ^ l.val) *
                (X : ℝ[X]) ^ (zStart m i c st.succ 0 + l.val * L) *
                (C (theta α β l.val) * (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i)) * (X : ℝ[X]) ^ l.val := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            dsimp only [e1]
            simp only [pow_zero, pow_one, theta, show l.val * (L + 1) = l.val * L + l.val by ring,
              pow_add, map_mul, map_add, map_one, map_pow, ← pow_mul]
            ring
          have hmerge2 : C (η ^ (R m i - z0)) *
              ((X : ℝ[X]) ^ e2 *
                (C (1 - β) * ∑ x : Fin (repeats m i), C (((2 : ℝ) ^ x.val) ^ 0 * (η⁻¹ ^ L) ^ x.val) * (X : ℝ[X]) ^ (x.val * (L + 1)) +
                 C (-α) * ∑ x : Fin (repeats m i), C (((2 : ℝ) ^ x.val) ^ 1 * (η⁻¹ ^ L) ^ x.val) * (X : ℝ[X]) ^ (x.val * (L + 1)))) =
              ∑ l : Fin (repeats m i), C (η ^ (R m i - z0) * (η⁻¹ ^ L) ^ l.val) *
                (X : ℝ[X]) ^ (zStart m i c st.succ 0 + l.val * L) *
                (C (1 - theta α β l.val) * (X : ℝ[X]) ^ nAt m i (7 + k + 1)) * (X : ℝ[X]) ^ l.val := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            dsimp only [e2]
            rw [show 7 + k + 1 = 8 + k by omega]
            simp only [pow_zero, pow_one, theta, show l.val * (L + 1) = l.val * L + l.val by ring,
              pow_add, map_mul, map_add, map_sub, map_one, map_neg, map_pow, ← pow_mul]
            ring
          rw [mul_add, hmerge1, hmerge2]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← zStart_mul_eta_eq h hη c l, ← zStart_shift_l m i c st.succ l.val]
          unfold layerD; dsimp only [k]; rw [ite_eq_right (by omega : ¬ depth m - 6 - tail m + u' < depth m - 6 - tail m)]
          rw [show 7 + (depth m - 6 - tail m + u') = 7 + (depth m - 6 - tail m) + u' by omega,
              show 7 + (depth m - 6 - tail m) + u' + 1 = 8 + (depth m - 6 - tail m) + u' by omega,
              show st.succ = ⟨1 + u', by omega⟩ from Fin.ext (by simp [st, add_comm])]
          ring
      obtain ⟨Wu, nu, Usum, hnu, hru, hUmem, hUdeg, ⟨bu, hbu⟩, hUbase⟩ := hstep_ind (tail m) le_rfl
      refine ⟨Wu, na + nu, Sprev + Usum, by rw [Nat.succ_mul, Nat.add_mul]; omega, hra.trans hru,
        Submodule.add_mem _ (hru.le hSmem) hUmem,
        (natDegree_add_le _ _).trans (max_le hSdeg hUdeg),
        ⟨bs + bu, by rw [hbs, hbu]; simp [liftP]⟩, ?_⟩
      rw [baseVal_add, hSbase, Finset.sum_range_succ, hUbase]
      simp only [show t' < S m by omega, ↓reduceDIte]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_comm]
      refine Finset.sum_congr rfl fun step _ => by
        simp only [step.isLt, ↓reduceDIte]
        rfl
  obtain ⟨Ws, ns, Ssum, hns, hrs, hSmem, hSdeg, ⟨bS, hbS⟩, hSbase⟩ := hbuild_short (S m) le_rfl
  set baseSub := Lsum + Ssum
  have hbase_eq : baseVal baseSub = ∑ y : Fin (rows m), baseVal (s3a.rowPoly y) := by
    dsimp only [baseSub]
    rw [baseVal_add, hLbase, hSbase]
    have hrow_sum : ∑ y : Fin (rows m), baseVal (s3a.rowPoly y) =
        ∑ c : Fin (S m), ∑ l : Fin (repeats m i),
          C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
          (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
          baseVal (chainReg m i spec α β (depth m - 6) c l) := by
      simp_rw [s3a.rowPoly_base]
      rw [← Finset.sum_biUnion]
      · have huniv : (Finset.univ.biUnion fun y : Fin (rows m) =>
            Finset.univ.filter fun c : Fin (S m) => rowOf m i c (Fin.last (tail m)) = y) = Finset.univ := by
          ext c; simp
        rw [huniv]
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro c hc1 hc2
        exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
    rw [hrow_sum]
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hsimp_1 : (∑ c : Fin (S m), if hc : c.val < S m then
        ∑ l : Fin (repeats m i), C (η ^ (R m i - zStart m i ⟨c.val, hc⟩ ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
          (X : ℝ[X]) ^ zStart m i ⟨c.val, hc⟩ ⟨0, Nat.zero_lt_succ _⟩ l.val *
          baseVal (chainReg m i spec α β (depth m - 6 - tail m) ⟨c.val, hc⟩ l)
        else 0) =
      ∑ c : Fin (S m), ∑ l : Fin (repeats m i),
        C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
        (X : ℝ[X]) ^ zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val *
        baseVal (chainReg m i spec α β (depth m - 6 - tail m) c l) :=
      Finset.sum_congr rfl fun c _ => by simp [c.isLt]
    have hsimp_2 : (∑ c : Fin (S m), if hc : c.val < S m then
        ∑ l : Fin (repeats m i), ∑ step : Fin (tail m),
          C (η ^ (R m i - zStart m i ⟨c.val, hc⟩ ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
          (X : ℝ[X]) ^ zStart m i ⟨c.val, hc⟩ step.succ l.val *
          layerD m i α β (depth m - 6 - tail m + step.val) ⟨c.val, hc⟩ l.val *
          (X : ℝ[X]) ^ l.val
        else 0) =
      ∑ c : Fin (S m), ∑ l : Fin (repeats m i), ∑ step : Fin (tail m),
        C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
        (X : ℝ[X]) ^ zStart m i c step.succ l.val *
        layerD m i α β (depth m - 6 - tail m + step.val) c l.val *
        (X : ℝ[X]) ^ l.val :=
      Finset.sum_congr rfl fun c _ => by simp [c.isLt]
    rw [hsimp_1, hsimp_2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have htel := baseVal_chainReg_telescope (spec := spec) h α β c l
    conv_rhs => rw [mul_assoc, htel, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun step _ => by ring
  have hg_le : n0 + ng + nl + ns ≤
      (2 * depth m + 1) * (6 * depth m + 193) + 64 +
      S m * (2 * depth m + 65 + 2 * (2 * depth m + 1)) +
      S m * tail m * (4 * depth m + 134) + 1 := by
    have h1 : n0 + ng ≤ (2 * depth m + 1) * (6 * depth m + 193) + 64 := by
      have hng' : ng ≤ (2 * depth m + 1) * (3 * (2 * depth m + 64)) :=
        hng.trans (Nat.mul_le_mul_right _ (by omega))
      calc n0 + ng
          ≤ (2 * depth m + 65) + (2 * depth m + 1) * (3 * (2 * depth m + 64)) := Nat.add_le_add hn0 hng'
        _ = (2 * depth m + 1) * (6 * depth m + 193) + 64 := by ring
    have h2 : nl ≤ S m * (2 * depth m + 65 + 2 * (2 * depth m + 1)) := by
      calc nl ≤ S m * (2 * depth m + 65 + 2 * (D + 1)) := hnl
        _ ≤ S m * (2 * depth m + 65 + 2 * (2 * depth m + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
    linarith
  exact ⟨{
    V := Ws
    gates := n0 + ng + nl + ns
    reach := ((hr0.trans hrg).trans hrl).trans hrs
    gates_le := hg_le
    baseSub := baseSub
    baseSub_mem := Submodule.add_mem _ (hrs.le hLmem) hSmem
    baseSub_deg := (natDegree_add_le _ _).trans (max_le hLdeg hSdeg)
    baseSub_const := ⟨bL + bS, by dsimp only [baseSub]; rw [hbL, hbS]; simp [liftP]⟩
    baseSub_base := hbase_eq
  }⟩

/-! ## Section 6: Stage 4B (Cell Gaps & Top Block) -/

/-- Cell load at the last step (sum of widths of pieces assigned to row `y`). -/
def cellLoad (m : ℕ) (i : Fin 8) (y : Fin (rows m)) : ℕ :=
  ∑ c ∈ (Finset.univ : Finset (Fin (S m))).filter (fun c => rowOf m i c (Fin.last (tail m)) = y),
    chunkPieceW m i c.val (Fin.last (tail m))

/-- Total load of row `y` across ALL steps `0 .. tail m` (equals `localStart` end). -/
def rowTotalLoad (m : ℕ) (i : Fin 8) (y : Fin (rows m)) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter
      (fun p => rowOf m i p.2 p.1 = y),
    chunkPieceW m i p.2.val p.1

lemma rowTotalLoad_le_rowLength {m : ℕ} {i : Fin 8} (h : Setup m i) (y : Fin (rows m)) :
    rowTotalLoad m i y ≤ rowLength m i := by
  set F := (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter (fun p => rowOf m i p.2 p.1 = y)
  by_cases hne : F.Nonempty
  · obtain ⟨pm, hpm, hpm_max⟩ := F.exists_min_image (fun p => p.1.val) hne
    -- Piece with smallest step and largest c is maximal in pieceLt!
    let Fmin := F.filter (fun p => p.1 = pm.1)
    have hFmin_ne : Fmin.Nonempty := ⟨pm, Finset.mem_filter.mpr ⟨hpm, rfl⟩⟩
    obtain ⟨p0, hp0, hp0_max⟩ := Fmin.exists_max_image (fun p => p.2.val) hFmin_ne
    have hp0F : p0 ∈ F := (Finset.mem_filter.mp hp0).1
    have hp0_step : p0.1 = pm.1 := (Finset.mem_filter.mp hp0).2
    have hrow0 : rowOf m i p0.2 p0.1 = y := (Finset.mem_filter.mp hp0F).2
    have hlt_all : ∀ p ∈ F, p ≠ p0 → pieceLt m p p0 := by
      intro p hp hne_p
      have hmin_le : pm.1.val ≤ p.1.val := hpm_max p hp
      rcases eq_or_lt_of_le (hp0_step ▸ hmin_le) with heq | hlt
      · have hpFmin : p ∈ Fmin := Finset.mem_filter.mpr ⟨hp, hp0_step ▸ Fin.ext heq.symm⟩
        have hc_le : p.2.val ≤ p0.2.val := hp0_max p hpFmin
        have hc_ne : p.2.val ≠ p0.2.val := fun hce => hne_p (Prod.ext (Fin.ext heq.symm) (Fin.ext hce))
        exact Or.inr ⟨heq.symm, lt_of_le_of_ne hc_le hc_ne⟩
      · exact Or.inl hlt
    have hsplit : F = insert p0 (F.filter fun p => pieceLt m p p0) := by
      ext p; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hp
        by_cases hpe : p = p0
        · exact Or.inl hpe
        · exact Or.inr ⟨hp, hlt_all p hp hpe⟩
      · rintro (rfl | ⟨hp, _⟩)
        · exact hp0F
        · exact hp
    have hnotmem : p0 ∉ F.filter (fun p => pieceLt m p p0) := by
      simp [pieceLt]
    unfold rowTotalLoad
    change ∑ p ∈ F, chunkPieceW m i p.2.val p.1 ≤ rowLength m i
    rw [hsplit, Finset.sum_insert hnotmem]
    have hloc_eq : ∑ p ∈ F.filter (fun p => pieceLt m p p0), chunkPieceW m i p.2.val p.1 =
        localStart m i p0.2 p0.1 := by
      unfold localStart
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, hrow0]
    rw [hloc_eq, add_comm]
    exact h.local_fit p0.2 p0.1
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    unfold rowTotalLoad; simp [F, hne]

/-- Stage 4B data: cell gaps (for every `(y, l)`) and top block `[free + rows * H, R]`. -/
structure Stage4BData (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β η : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0)
    (s2 : Stage2Data m i spec α β s0 s1) (s3a : Stage3AData m i spec α β η s0 s1 s2)
    (s3b : Stage3BData m i spec α β η s0 s1 s2 s3a)
    (s4a : Stage4AData m i spec α β η s0 s1 s2 s3a s3b) where
  V : Register (Param (ParamIdx m i spec))
  gates : ℕ
  reach : Reachable (R m i) (MvPolynomial.X .eps) s4a.V V gates
  gates_le : gates ≤
    rows m * repeats m i * (2 * depth m + 68) +
    (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i +
    up (4 * Segment.β m i) (A₀ m i) + (2 * depth m + 67)
  gapPoly : (Param (ParamIdx m i spec))[X]
  topPoly : (Param (ParamIdx m i spec))[X]
  gapPoly_mem : gapPoly ∈ V
  topPoly_mem : topPoly ∈ V
  gapPoly_deg : gapPoly.natDegree ≤ R m i
  topPoly_deg : topPoly.natDegree ≤ R m i
  gapPoly_base : baseVal gapPoly = 0
  topPoly_base : baseVal topPoly = 0
  gapPoly_eq : gapPoly =
    ∑ y : Fin (rows m), ∑ l : Fin (repeats m i),
      (X : (Param (ParamIdx m i spec))[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) *
      ∑ d : Fin (rowLength m i - rowTotalLoad m i y),
        C (MvPolynomial.X (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val
  topPoly_eq : topPoly =
    (X : (Param (ParamIdx m i spec))[X]) ^ (free m i + rows m * H m i) *
      ∑ d : Fin (R m i + 1 - (free m i + rows m * H m i)),
        C (MvPolynomial.X (ParamIdx.top ⟨free m i + rows m * H m i + d.val, by omega⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val

set_option maxHeartbeats 600000 in
theorem build_stage4B {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (α β η : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0)
    (s2 : Stage2Data m i spec α β s0 s1) (s3a : Stage3AData m i spec α β η s0 s1 s2)
    (s3b : Stage3BData m i spec α β η s0 s1 s2 s3a)
    (s4a : Stage4AData m i spec α β η s0 s1 s2 s3a s3b) :
    Nonempty (Stage4BData m i spec α β η s0 s1 s2 s3a s3b s4a) := by
  have hA0_pos : 0 < A₀ m i := h.room.starting.2.2.2
  have hM_pos : 0 < repeats m i := h.room.starting.1
  have hs0_V : s0.V ≤ s4a.V := ((s1.reach.le.trans s2.reach.le).trans (s3a.reach.le.trans s3b.reach.le)).trans s4a.reach.le
  have hgap_build_one : ∀ (y : Fin (rows m)) (l : Fin (repeats m i))
      (Vy : Register (Param (ParamIdx m i spec))),
      s0.V ≤ Vy →
      ∃ (Wy : Register (Param (ParamIdx m i spec))) (ny : ℕ),
        ny ≤ (2 * depth m + 66) + up (rowLength m i - rowTotalLoad m i y) (A₀ m i) ∧
        Reachable (R m i) (MvPolynomial.X .eps) Vy Wy ny ∧
        ((X : (Param (ParamIdx m i spec))[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) *
          ∑ d : Fin (rowLength m i - rowTotalLoad m i y),
            C (MvPolynomial.X (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val) ∈ Wy := by
    intro y l Vy hVy
    set start := free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y
    set w := rowLength m i - rowTotalLoad m i y
    have hload := rowTotalLoad_le_rowLength h y
    have hstart_w : start + w ≤ R m i := by
      have hy : y.val + 1 ≤ rows m := y.isLt
      have hl : l.val + 1 ≤ repeats m i := l.isLt
      have h1 : start + w = free m i + H m i * y.val + (l.val + 1) * rowLength m i := by
        dsimp only [start, w]; ring_nf; omega
      have h2 : (l.val + 1) * rowLength m i ≤ H m i := by
        unfold H; exact Nat.mul_le_mul_right _ hl
      have h3 : H m i * y.val + H m i ≤ rows m * H m i := by
        calc H m i * y.val + H m i = (y.val + 1) * H m i := by ring
          _ ≤ rows m * H m i := Nat.mul_le_mul_right _ hy
      have h4 : (l.val + 1) * rowLength m i = l.val * rowLength m i + rowLength m i := by ring
      have := h.baseSub_le; omega
    obtain ⟨W1, n1, hn1, hr1, hXst⟩ :=
      reachable_monomial_from_stage0 h s0 hVy start (by omega)
    let cfn : ℕ → Param (ParamIdx m i spec) := fun d =>
      if hd : d < rowLength m i then MvPolynomial.X (ParamIdx.gap y l ⟨d, hd⟩) else 0
    obtain ⟨W2, hr2, hmem2⟩ :=
      reachable_shifted_block (r := R m i) (ε := MvPolynomial.X .eps) hA0_pos
        (fun j hj => hr1.le (hVy (s0.A0_mem j (le_of_lt hj))))
        (hr1.le (hVy (s0.A0_mem (A₀ m i) le_rfl)))
        start w hXst (by omega) cfn
    have heq_sum : (∑ d ∈ Finset.range w, C (cfn d) * (X : (Param (ParamIdx m i spec))[X]) ^ d) =
        ∑ d : Fin w, C (MvPolynomial.X (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd' : d.val < rowLength m i := lt_of_lt_of_le d.isLt (Nat.sub_le _ _)
      simp [cfn, hd']
    exact ⟨W2, n1 + (up w (A₀ m i) + 1), by linarith, hr1.trans hr2, by rwa [heq_sum] at hmem2⟩
  -- Induct over all (y, l) pairs
  let pairs : List (Fin (rows m) × Fin (repeats m i)) :=
    (List.finRange (rows m)).flatMap fun y => (List.finRange (repeats m i)).map fun l => (y, l)
  have hpairs_len : pairs.length = rows m * repeats m i := by
    simp [pairs, List.length_flatMap, List.map_const', List.sum_replicate]
  have hbuild_list : ∀ (L : List (Fin (rows m) × Fin (repeats m i))),
      ∃ (Wg : Register (Param (ParamIdx m i spec))) (ng : ℕ),
        ng ≤ (L.map fun p => (2 * depth m + 66) + up (rowLength m i - rowTotalLoad m i p.1) (A₀ m i)).sum ∧
        Reachable (R m i) (MvPolynomial.X .eps) s4a.V Wg ng ∧
        ∀ p ∈ L,
          ((X : (Param (ParamIdx m i spec))[X]) ^ (free m i + H m i * p.1.val + p.2.val * rowLength m i + rowTotalLoad m i p.1) *
            ∑ d : Fin (rowLength m i - rowTotalLoad m i p.1),
              C (MvPolynomial.X (ParamIdx.gap p.1 p.2 ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val) ∈ Wg := by
    intro L
    induction L with
    | nil => exact ⟨s4a.V, 0, by simp, .refl _, fun _ h => by cases h⟩
    | cons p ps ih =>
      obtain ⟨Wa, na, hna, hra, hma⟩ := ih
      obtain ⟨Wb, nb, hnb, hrb, hmb⟩ := hgap_build_one p.1 p.2 Wa (hs0_V.trans hra.le)
      refine ⟨Wb, na + nb, by simp only [List.map_cons, List.sum_cons]; linarith, hra.trans hrb, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hmb
      · exact hrb.le (hma q hq')
  obtain ⟨Wg, ng, hng, hrg, hmg⟩ := hbuild_list pairs
  -- Top block
  set topStart := free m i + rows m * H m i
  set topW := R m i + 1 - topStart
  have htop_le : topStart ≤ R m i := by have := h.baseSub_le; omega
  obtain ⟨Wt1, nt1, hnt1, hrt1, hXt⟩ :=
    reachable_monomial_from_stage0 h s0 (hs0_V.trans hrg.le) topStart htop_le
  let topFn : ℕ → Param (ParamIdx m i spec) := fun d =>
    if hd : topStart + d < R m i + 1 then MvPolynomial.X (ParamIdx.top ⟨topStart + d, hd⟩) else 0
  obtain ⟨Wt2, hrt2, htop_mem⟩ :=
    reachable_shifted_block (r := R m i) (ε := MvPolynomial.X .eps) hA0_pos
      (fun j hj => hrt1.le (hrg.le (hs0_V (s0.A0_mem j (le_of_lt hj)))))
      (hrt1.le (hrg.le (hs0_V (s0.A0_mem (A₀ m i) le_rfl))))
      topStart topW hXt (by omega) topFn
  have htop_eq_fn : (∑ d ∈ Finset.range topW, C (topFn d) * (X : (Param (ParamIdx m i spec))[X]) ^ d) =
      ∑ d : Fin topW, C (MvPolynomial.X (ParamIdx.top ⟨topStart + d.val, by omega⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd' : topStart + d.val < R m i + 1 := by omega
    dsimp only [topFn]
    exact congrArg (fun x => C x * (X : (Param (ParamIdx m i spec))[X]) ^ d.val) (dite_eq_left hd')
  rw [htop_eq_fn] at htop_mem
  have htop_up : up topW (A₀ m i) ≤ up (4 * Segment.β m i) (A₀ m i) + 1 := by
    have hReq : R m i = free m i + rows m * H m i + A₀ m i * up (4 * Segment.β m i) (A₀ m i) := rfl
    have htopW_eq : topW = A₀ m i * up (4 * Segment.β m i) (A₀ m i) + 1 := by
      dsimp only [topW, topStart]; rw [hReq]; omega
    have h1 := (up_bounds topW (A₀ m i) hA0_pos).2
    by_contra hgt
    have : A₀ m i * (up (4 * Segment.β m i) (A₀ m i) + 2) ≤ A₀ m i * up topW (A₀ m i) :=
      Nat.mul_le_mul_left _ (by omega)
    linarith
  set gapPoly : (Param (ParamIdx m i spec))[X] :=
    ∑ y : Fin (rows m), ∑ l : Fin (repeats m i),
      (X : (Param (ParamIdx m i spec))[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) *
      ∑ d : Fin (rowLength m i - rowTotalLoad m i y),
        C (MvPolynomial.X (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val
  set topPoly : (Param (ParamIdx m i spec))[X] :=
    (X : (Param (ParamIdx m i spec))[X]) ^ topStart *
      ∑ d : Fin topW, C (MvPolynomial.X (ParamIdx.top ⟨topStart + d.val, by omega⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val
  have hgap_mem : gapPoly ∈ Wt2 := by
    refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun l _ => ?_
    exact (hrt1.trans hrt2).le (hmg (y, l) (by simp [pairs]))
  have hgap_deg : gapPoly.natDegree ≤ R m i := by
    refine natDegree_sum_le_of_forall_le _ _ fun y _ =>
      natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    by_cases hw0 : rowLength m i - rowTotalLoad m i y = 0
    · simp [hw0]
    · refine natDegree_mul_le.trans ?_
      have hd1 := natDegree_X_pow_le (R := Param (ParamIdx m i spec)) (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y)
      have hd2 : (∑ d : Fin (rowLength m i - rowTotalLoad m i y),
          C (MvPolynomial.X (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val).natDegree ≤
          rowLength m i - rowTotalLoad m i y - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
        exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le d.val).trans (by omega))
      have hload := rowTotalLoad_le_rowLength h y
      have hy : y.val + 1 ≤ rows m := y.isLt
      have hl : l.val + 1 ≤ repeats m i := l.isLt
      have h2 : (l.val + 1) * rowLength m i ≤ H m i := by unfold H; exact Nat.mul_le_mul_right _ hl
      have h3 : H m i * y.val + H m i ≤ rows m * H m i := by
        calc H m i * y.val + H m i = (y.val + 1) * H m i := by ring
          _ ≤ rows m * H m i := Nat.mul_le_mul_right _ hy
      have h4 : (l.val + 1) * rowLength m i = l.val * rowLength m i + rowLength m i := by ring
      have := h.baseSub_le; omega
  have htop_deg : topPoly.natDegree ≤ R m i := by
    refine natDegree_mul_le.trans ?_
    have hd1 := natDegree_X_pow_le (R := Param (ParamIdx m i spec)) topStart
    have hd2 : (∑ d : Fin topW,
        C (MvPolynomial.X (ParamIdx.top ⟨topStart + d.val, by omega⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val).natDegree ≤
        topW - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le d.val).trans (by omega))
    omega
  have hg_le : ng + nt1 + (up topW (A₀ m i) + 1) ≤
      rows m * repeats m i * (2 * depth m + 68) +
      (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i +
      up (4 * Segment.β m i) (A₀ m i) + (2 * depth m + 67) := by
    have hmap_sum : (pairs.map fun p => (2 * depth m + 66) + up (rowLength m i - rowTotalLoad m i p.1) (A₀ m i)).sum =
        rows m * repeats m i * (2 * depth m + 66) +
        repeats m i * ∑ y : Fin (rows m), up (rowLength m i - rowTotalLoad m i y) (A₀ m i) := by
      have hflat : ∀ (f : Fin (rows m) × Fin (repeats m i) → ℕ),
          (pairs.map f).sum = ∑ y : Fin (rows m), ∑ l : Fin (repeats m i), f (y, l) := by
        intro f
        dsimp only [pairs]
        rw [List.map_flatMap]
        have hsum_fm : ∀ (l : List (Fin (rows m))),
            ((l.flatMap fun y => ((List.finRange (repeats m i)).map fun x => (y, x)).map f)).sum =
            (l.map fun y => ∑ x : Fin (repeats m i), f (y, x)).sum := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
            congr 1
            rw [← List.sum_ofFn]
            simp only [List.map_map, Function.comp_def]
            congr 1
            apply List.ext_getElem <;> simp
        rw [hsum_fm, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem <;> simp
      rw [hflat]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h2 : ∑ y : Fin (rows m), repeats m i * up (rowLength m i - rowTotalLoad m i y) (A₀ m i) =
          repeats m i * ∑ y : Fin (rows m), up (rowLength m i - rowTotalLoad m i y) (A₀ m i) :=
        (Finset.mul_sum _ _ _).symm
      rw [h2]; ring
    have hsum_load : ∑ y : Fin (rows m), rowTotalLoad m i y = actual m i / repeats m i := by
      unfold rowTotalLoad
      rw [← Finset.sum_biUnion]
      · have huniv : (Finset.univ.biUnion fun y : Fin (rows m) =>
            (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter (fun p => rowOf m i p.2 p.1 = y)) =
            Finset.univ := by ext p; simp
        rw [huniv, Fintype.sum_prod_type_right]
        have hct : (∑ c : Fin (S m), ∑ s : Fin (tail m + 1), chunkPieceW m i c.val s) =
            ∑ c ∈ Finset.range (S m), chunkTotal (chunkPieceW m i) c := by
          rw [← Fin.sum_univ_eq_sum_range]; rfl
        exact hct.trans (sum_chunkTotal_eq_div m i h.room)
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hsum_gap : ∑ y : Fin (rows m), (rowLength m i - rowTotalLoad m i y) ≤
        rows m * (W m i + repeats m i) := by
      have h1 : ∑ y : Fin (rows m), (rowLength m i - rowTotalLoad m i y) +
          ∑ y : Fin (rows m), rowTotalLoad m i y = rows m * rowLength m i := by
        rw [← Finset.sum_add_distrib]
        calc ∑ y : Fin (rows m), ((rowLength m i - rowTotalLoad m i y) + rowTotalLoad m i y)
            = ∑ _y : Fin (rows m), rowLength m i := Finset.sum_congr rfl fun y _ =>
                Nat.sub_add_cancel (rowTotalLoad_le_rowLength h y)
          _ = rows m * rowLength m i := by simp
      rw [hsum_load] at h1
      have hrows_pos : 0 < rows m := pow_pos (q_pos m) 3
      have hrl_ub : repeats m i * (rows m * rowLength m i) ≤
          actual m i + rows m * repeats m i * (W m i + repeats m i) := by
        have hup := (up_bounds (actual m i) (rows m * repeats m i ^ 2)
          (Nat.mul_pos hrows_pos (pow_pos hM_pos 2))).2
        unfold rowLength
        calc repeats m i * (rows m * (repeats m i * up (actual m i) (rows m * repeats m i ^ 2) + W m i))
            = (rows m * repeats m i ^ 2) * up (actual m i) (rows m * repeats m i ^ 2) +
                rows m * repeats m i * W m i := by ring
          _ ≤ (actual m i + rows m * repeats m i ^ 2) + rows m * repeats m i * W m i := by omega
          _ = actual m i + rows m * repeats m i * (W m i + repeats m i) := by ring
      have hmul_eq : repeats m i * (actual m i / repeats m i) = actual m i := by
        have hdvd : repeats m i ∣ actual m i := by
          rw [← sum_chunkTotal_mul m i h.room]
          exact dvd_mul_left _ _
        exact Nat.mul_div_cancel' hdvd
      have htot_mul : repeats m i * ∑ y : Fin (rows m), (rowLength m i - rowTotalLoad m i y) + actual m i ≤
          repeats m i * (rows m * (W m i + repeats m i)) + actual m i := by
        calc repeats m i * ∑ y : Fin (rows m), (rowLength m i - rowTotalLoad m i y) + actual m i
            = repeats m i * (∑ y : Fin (rows m), (rowLength m i - rowTotalLoad m i y) +
                actual m i / repeats m i) := by rw [mul_add, hmul_eq]
          _ = repeats m i * (rows m * rowLength m i) := by rw [h1]
          _ ≤ actual m i + rows m * repeats m i * (W m i + repeats m i) := hrl_ub
          _ = repeats m i * (rows m * (W m i + repeats m i)) + actual m i := by ring
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right htot_mul) hM_pos
    have hup_sum : repeats m i * ∑ y : Fin (rows m), up (rowLength m i - rowTotalLoad m i y) (A₀ m i) ≤
        (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i + rows m * repeats m i := by
      have h1 : ∀ y : Fin (rows m),
          A₀ m i * up (rowLength m i - rowTotalLoad m i y) (A₀ m i) ≤
          (rowLength m i - rowTotalLoad m i y) + A₀ m i := fun y =>
        le_of_lt (up_bounds _ _ hA0_pos).2
      have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (rows m)))) fun y _ => h1 y
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have h3 : A₀ m i * (repeats m i * ∑ y : Fin (rows m), up (rowLength m i - rowTotalLoad m i y) (A₀ m i)) ≤
          rows m * repeats m i * (W m i + repeats m i) + A₀ m i * (rows m * repeats m i) := by
        calc A₀ m i * (repeats m i * ∑ y : Fin (rows m), up (rowLength m i - rowTotalLoad m i y) (A₀ m i))
            = repeats m i * (A₀ m i * ∑ y : Fin (rows m), up (rowLength m i - rowTotalLoad m i y) (A₀ m i)) := by ring
          _ ≤ repeats m i * ((∑ y : Fin (rows m), (rowLength m i - rowTotalLoad m i y)) + rows m * A₀ m i) :=
              Nat.mul_le_mul_left _ h2
          _ ≤ repeats m i * (rows m * (W m i + repeats m i) + rows m * A₀ m i) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum_gap _)
          _ = rows m * repeats m i * (W m i + repeats m i) + A₀ m i * (rows m * repeats m i) := by ring
      have h4 : repeats m i * ∑ y : Fin (rows m), up (rowLength m i - rowTotalLoad m i y) (A₀ m i) ≤
          (rows m * repeats m i * (W m i + repeats m i) + A₀ m i * (rows m * repeats m i)) / A₀ m i :=
        (Nat.le_div_iff_mul_le hA0_pos).mpr (by rw [mul_comm]; exact h3)
      rw [Nat.add_mul_div_left _ _ hA0_pos] at h4
      exact h4
    rw [hmap_sum] at hng
    have hrm_add : rows m * repeats m i * (2 * depth m + 66) + rows m * repeats m i ≤
        rows m * repeats m i * (2 * depth m + 68) := by nlinarith
    omega
  exact ⟨{
    V := Wt2
    gates := ng + nt1 + (up topW (A₀ m i) + 1)
    reach := (hrg.trans hrt1).trans hrt2
    gates_le := hg_le
    gapPoly := gapPoly
    topPoly := topPoly
    gapPoly_mem := hgap_mem
    topPoly_mem := htop_mem
    gapPoly_deg := hgap_deg
    topPoly_deg := htop_deg
    gapPoly_base := by
      dsimp only [gapPoly]; rw [baseVal_sum]
      refine Finset.sum_eq_zero fun y _ => by
        rw [baseVal_sum]; refine Finset.sum_eq_zero fun l _ => by
          rw [baseVal_mul, baseVal_sum]
          have : ∑ d : Fin (rowLength m i - rowTotalLoad m i y),
              baseVal (C (MvPolynomial.X (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val) = 0 :=
            Finset.sum_eq_zero fun d _ => by rw [← smul_eq_C_mul, baseVal_smul_X_eq_zero]
          rw [this, mul_zero]
    topPoly_base := by
      dsimp only [topPoly]; rw [baseVal_mul, baseVal_sum]
      have : ∑ d : Fin topW,
          baseVal (C (MvPolynomial.X (ParamIdx.top ⟨topStart + d.val, by omega⟩) : Param (ParamIdx m i spec)) * (X : (Param (ParamIdx m i spec))[X]) ^ d.val) = 0 :=
        Finset.sum_eq_zero fun d _ => by rw [← smul_eq_C_mul, baseVal_smul_X_eq_zero]
      rw [this, mul_zero]
    gapPoly_eq := rfl
    topPoly_eq := rfl
  }⟩

/-! ## Section 7: Combined Circuit Data (`build_circuit`) -/

/-- Final output of Stages 0–4: a scheduled polynomial `poly` of degree `≤ R m i`
in `≤ m` gates with `baseVal poly = 0` and exact tangent expansion. -/
structure CircuitData (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β η : ℝ) where
  gates : ℕ
  gates_le : gates ≤ m
  poly : (Param (ParamIdx m i spec))[X]
  run : Schedule (R m i) (MvPolynomial.X .eps) (start (Param (ParamIdx m i spec))) gates poly
  poly_deg : poly.natDegree ≤ R m i
  poly_base : baseVal poly = 0
  poly_tan : ∀ v : Point (ParamIdx m i spec), v .eps = 0 →
    tangent poly v =
      (∑ c : Fin (S m), ∑ l : Fin (repeats m i),
        C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
        (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
        tangent (finalSide m i spec α β c l) v) +
      (∑ l : Fin (repeats m i), ∑ c : Fin (S m),
        C (η ^ (R m i - (l.val * (S m * U m i) + c.val * U m i))) *
        (X : ℝ[X]) ^ (l.val * (S m * U m i) + c.val * U m i) *
        tangent (freeSide m i spec α β c l) v) +
      (∑ y : Fin (rows m), ∑ l : Fin (repeats m i),
        (X : ℝ[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) *
        ∑ d : Fin (rowLength m i - rowTotalLoad m i y),
          C (v (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩)) * (X : ℝ[X]) ^ d.val) +
      (X : ℝ[X]) ^ (free m i + rows m * H m i) *
        ∑ d : Fin (R m i + 1 - (free m i + rows m * H m i)),
          C (v (ParamIdx.top ⟨free m i + rows m * H m i + d.val, by omega⟩)) * (X : ℝ[X]) ^ d.val

set_option maxHeartbeats 600000 in
/-- Assemble Stages 0–4 into `CircuitData` under `Setup m i` and `depth m ≤ S m`. -/
theorem build_circuit {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (hN : spec.N = N i) (hu : spec.u = u i) (hdS : depth m ≤ S m)
    (α β η : ℝ) (hη : η ≠ 0) :
    Nonempty (CircuitData m i spec α β η) := by
  obtain ⟨s0⟩ := build_stage0 (spec := spec) h
  obtain ⟨s1⟩ := build_stage1 h hwf hdeg α β s0
  obtain ⟨s2⟩ := build_stage2 h hwf hdeg hN hu α β s0 s1
  obtain ⟨s3a⟩ := build_stage3A h hwf hdeg hN hu α β η s0 s1 s2
  obtain ⟨s3b⟩ := build_stage3B h hwf hdeg hN hu α β η s0 s1 s2 s3a
  obtain ⟨s4a⟩ := build_stage4A h hwf hdeg α β η hη s0 s1 s2 s3a s3b
  obtain ⟨s4b⟩ := build_stage4B h α β η s0 s1 s2 s3a s3b s4a
  set rowSum := ∑ y : Fin (rows m), s3a.rowPoly y
  set outPoly := rowSum + s3b.freePoly - s4a.baseSub + s4b.gapPoly + s4b.topPoly
  have hrowSum_mem : rowSum ∈ s4b.V :=
    Submodule.sum_mem _ fun y _ => s4b.reach.le (s4a.reach.le (s3b.reach.le (s3a.rowPoly_mem y)))
  have hout_mem : outPoly ∈ s4b.V := by
    dsimp only [outPoly]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ hrowSum_mem (s4b.reach.le (s4a.reach.le s3b.freePoly_mem)))
      (s4b.reach.le s4a.baseSub_mem)) s4b.gapPoly_mem) s4b.topPoly_mem
  have htot_reach :=
    (((((s0.reach.trans s1.reach).trans s2.reach).trans s3a.reach).trans s3b.reach).trans s4a.reach).trans s4b.reach
  set totalGates := s0.gates + (spec.N - spec.w 0) * M₀ m i + ((depth m - 6) * A m i + s2.overhead) +
    s3a.gates + s3b.gates + s4a.gates + s4b.gates
  have hsched : Schedule (R m i) (MvPolynomial.X .eps) (start _) totalGates outPoly :=
    htot_reach.toSchedule hout_mem
  have hgates_le : totalGates ≤ m := by
    have hmain1 : A₀ m i + (spec.N - spec.w 0) * M₀ m i = n₇ m i := by
      unfold A₀ n₇
      rw [← hdeg.w0_eq, ← hN, ← Nat.add_mul]
      have : spec.w 0 ≤ spec.N := by
        rw [← hdeg.Ns0_eq, ← hdeg.Ns6_eq]; exact hdeg.Ns_le_of_le (Fin.zero_le _)
      rw [Nat.add_sub_of_le this]
    have hU_eq : n₇ m i + (depth m - 6) * A m i = U m i := rfl
    have hM_pair : repeats m i * (S m / 2) + repeats m i * ((S m + 1) / 2) = A m i := by
      rw [← Nat.mul_add]; unfold A; rw [show S m / 2 + (S m + 1) / 2 = S m by omega, mul_comm]
    have hS0 := s0.gates_le
    have hS2 := s2.overhead_le
    have hS3a := s3a.gates_le
    have hS3b := s3b.gates_le
    have hS4a := s4a.gates_le
    have hS4b := s4b.gates_le
    have hbud := h.budget
    unfold overheadBound at hbud
    have hrows_le_S : rows m ≤ S m := by
      have hq1 : 1 ≤ q m := q_pos m
      have hpow : q m ^ 3 ≤ q m ^ 6 := Nat.pow_le_pow_right hq1 (by decide)
      calc rows m = q m ^ 3 := rfl
        _ ≤ q m ^ 6 := hpow
        _ ≤ 2 * q m ^ 6 := Nat.le_mul_of_pos_left _ (by decide)
        _ = S m := rfl
    have hdt_le : depth m - 6 ≤ S m := le_trans (Nat.sub_le _ _) hdS
    have hS_pos : 1 ≤ S m := by
      unfold S
      exact Nat.mul_pos (by decide) (pow_pos (pow_pos (by norm_num : (0 : ℕ) < 2) _) _)
    have hM1 : 1 ≤ repeats m i := h.room.starting.1
    have hrows1 : 1 ≤ rows m := pow_pos (q_pos m) 3
    have hmul_b1 : (depth m - 6) * (5 * (2 * depth m + 65) + 2 * S m) ≤
        12 * (S m * (depth m + 64)) := by
      have ha : 5 * (2 * depth m + 65) ≤ 10 * (depth m + 64) := by linarith
      calc (depth m - 6) * (5 * (2 * depth m + 65) + 2 * S m)
          = (depth m - 6) * (5 * (2 * depth m + 65)) + (depth m - 6) * (2 * S m) := Nat.mul_add _ _ _
        _ ≤ S m * (10 * (depth m + 64)) + (depth m + 64) * (2 * S m) :=
            Nat.add_le_add (Nat.mul_le_mul hdt_le ha) (Nat.mul_le_mul (by omega) le_rfl)
        _ = 12 * (S m * (depth m + 64)) := by ring
    have hmul_b2 : tail m * S m * (2 * depth m + 67) ≤
        2 * (S m * tail m * (depth m + 64)) := by
      calc tail m * S m * (2 * depth m + 67)
          ≤ tail m * S m * (2 * (depth m + 64)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (S m * tail m * (depth m + 64)) := by ring
    have hmul_b3 : (2 * S m + 2 * rows m + 1) * (2 * depth m + 65) ≤
        10 * (S m * (depth m + 64)) := by
      calc (2 * S m + 2 * rows m + 1) * (2 * depth m + 65)
          ≤ (5 * S m) * (2 * (depth m + 64)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 10 * (S m * (depth m + 64)) := by ring
    have hmul_b4 : (2 * S m + 2) * (2 * depth m + 65) ≤
        8 * (S m * (depth m + 64)) := by
      calc (2 * S m + 2) * (2 * depth m + 65)
          ≤ (4 * S m) * (2 * (depth m + 64)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 8 * (S m * (depth m + 64)) := by ring
    have hmul_b5 : (2 * depth m + 1) * (6 * depth m + 193) ≤
        18 * (S m * (depth m + 64)) := by
      calc (2 * depth m + 1) * (6 * depth m + 193)
          ≤ (3 * S m) * (6 * (depth m + 64)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 18 * (S m * (depth m + 64)) := by ring
    have hmul_b6 : S m * (2 * depth m + 65 + 2 * (2 * depth m + 1)) ≤
        6 * (S m * (depth m + 64)) := by
      calc S m * (2 * depth m + 65 + 2 * (2 * depth m + 1))
          ≤ S m * (6 * (depth m + 64)) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (S m * (depth m + 64)) := by ring
    have hmul_b7 : S m * tail m * (4 * depth m + 134) ≤
        4 * (S m * tail m * (depth m + 64)) := by
      calc S m * tail m * (4 * depth m + 134)
          ≤ S m * tail m * (4 * (depth m + 64)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (S m * tail m * (depth m + 64)) := by ring
    have hmul_b8 : rows m * repeats m i * (2 * depth m + 68) ≤
        2 * (rows m * repeats m i * (depth m + 64)) := by
      calc rows m * repeats m i * (2 * depth m + 68)
          ≤ rows m * repeats m i * (2 * (depth m + 64)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (rows m * repeats m i * (depth m + 64)) := by ring
    have hmul_b9 : repeats m i * rows m + rows m * (repeats m i + 1) + repeats m i ≤
        4 * (rows m * repeats m i * (depth m + 64)) := by
      have h1 : rows m ≤ rows m * repeats m i := Nat.le_mul_of_pos_right _ hM1
      have h2 : repeats m i ≤ rows m * repeats m i := Nat.le_mul_of_pos_left _ hrows1
      calc repeats m i * rows m + rows m * (repeats m i + 1) + repeats m i
          = rows m * repeats m i + rows m * repeats m i + rows m + repeats m i := by ring
        _ ≤ 4 * (rows m * repeats m i) := by omega
        _ ≤ 4 * (rows m * repeats m i * (depth m + 64)) :=
            Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ (by omega))
    have hStail : S m * (tail m + 4) * (depth m + 64) =
        S m * tail m * (depth m + 64) + 4 * (S m * (depth m + 64)) := by ring
    have hsum_ov :
        (2 * depth m + 64) + 512 + 2 * (W m i / repeats m i) + 2 +
        s2.overhead +
        ((2 * S m + 2 * rows m + 1) * (2 * depth m + 65) + repeats m i * rows m + rows m * (repeats m i + 1)) +
        ((2 * S m + 2) * (2 * depth m + 65) + repeats m i) +
        s4a.gates + s4b.gates ≤
        64 * (S m * (tail m + 4) * (depth m + 64) +
              W m i / repeats m i +
              rows m * repeats m i * (depth m + 64) +
              up (4 * Segment.β m i) (A₀ m i) +
              (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i +
              depth m + 256) := by
      have hT1 : s2.overhead ≤ 12 * (S m * (depth m + 64)) + 2 * (S m * tail m * (depth m + 64)) :=
        hS2.trans (Nat.add_le_add hmul_b1 hmul_b2)
      have hT2 : s4a.gates ≤ 18 * (S m * (depth m + 64)) + 64 + 6 * (S m * (depth m + 64)) +
          4 * (S m * tail m * (depth m + 64)) + 1 :=
        hS4a.trans (by
          refine Nat.add_le_add_right ?_ 1
          refine Nat.add_le_add ?_ hmul_b7
          exact Nat.add_le_add (Nat.add_le_add_right hmul_b5 64) hmul_b6)
      have hT3 : s4b.gates ≤ 2 * (rows m * repeats m i * (depth m + 64)) +
          (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i +
          up (4 * Segment.β m i) (A₀ m i) + (2 * depth m + 67) :=
        hS4b.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hmul_b8 _) _) _)
      rw [hStail]
      have hterm_S : 12 * (S m * (depth m + 64)) + 10 * (S m * (depth m + 64)) +
          8 * (S m * (depth m + 64)) + 18 * (S m * (depth m + 64)) +
          6 * (S m * (depth m + 64)) ≤ 64 * (4 * (S m * (depth m + 64))) := by omega
      have hterm_St : 2 * (S m * tail m * (depth m + 64)) +
          4 * (S m * tail m * (depth m + 64)) ≤ 64 * (S m * tail m * (depth m + 64)) := by omega
      have hterm_rr : 2 * (rows m * repeats m i * (depth m + 64)) +
          4 * (rows m * repeats m i * (depth m + 64)) ≤
          64 * (rows m * repeats m i * (depth m + 64)) := by omega
      have hterm_rest : (2 * depth m + 64) + 512 + 2 * (W m i / repeats m i) + 2 +
          64 + 1 + (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i +
          up (4 * Segment.β m i) (A₀ m i) + (2 * depth m + 67) ≤
          64 * (W m i / repeats m i + up (4 * Segment.β m i) (A₀ m i) +
            (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i + depth m + 256) := by
        set d := depth m
        set a := W m i / repeats m i
        set b := up (4 * Segment.β m i) (A₀ m i)
        set c := (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i
        clear * -
        have _ := Nat.zero_le d
        have _ := Nat.zero_le a
        have _ := Nat.zero_le b
        have _ := Nat.zero_le c
        linarith
      linarith
    have htot_le_bud : totalGates ≤ U m i + A m i +
        64 * (S m * (tail m + 4) * (depth m + 64) +
              W m i / repeats m i +
              rows m * repeats m i * (depth m + 64) +
              up (4 * Segment.β m i) (A₀ m i) +
              (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i +
              depth m + 256) := by
      dsimp only [totalGates]
      linarith
    exact htot_le_bud.trans hbud
  have hout_deg : outPoly.natDegree ≤ R m i := by
    dsimp only [outPoly]
    have hrow_deg : rowSum.natDegree ≤ R m i :=
      natDegree_sum_le_of_forall_le _ _ fun y _ => s3a.rowPoly_deg y
    have hsub_deg : (rowSum + s3b.freePoly - s4a.baseSub).natDegree ≤ R m i := by
      rw [sub_eq_add_neg]
      exact (natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le hrow_deg s3b.freePoly_deg))
        (by simpa using s4a.baseSub_deg))
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le hsub_deg s4b.gapPoly_deg)) s4b.topPoly_deg)
  have hout_base : baseVal outPoly = 0 := by
    dsimp only [outPoly]
    rw [baseVal_add, baseVal_add, sub_eq_add_neg, baseVal_add, baseVal_add,
        baseVal_neg, s4b.gapPoly_base, s4b.topPoly_base, add_zero, add_zero,
        s3b.freePoly_base, add_zero, s4a.baseSub_base]
    dsimp only [rowSum]; rw [baseVal_sum]; ring
  have hout_tan : ∀ v : Point (ParamIdx m i spec), v .eps = 0 →
      tangent outPoly v =
        (∑ c : Fin (S m), ∑ l : Fin (repeats m i),
          C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
          (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
          tangent (finalSide m i spec α β c l) v) +
        (∑ l : Fin (repeats m i), ∑ c : Fin (S m),
          C (η ^ (R m i - (l.val * (S m * U m i) + c.val * U m i))) *
          (X : ℝ[X]) ^ (l.val * (S m * U m i) + c.val * U m i) *
          tangent (freeSide m i spec α β c l) v) +
        (∑ y : Fin (rows m), ∑ l : Fin (repeats m i),
          (X : ℝ[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) *
          ∑ d : Fin (rowLength m i - rowTotalLoad m i y),
            C (v (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩)) * (X : ℝ[X]) ^ d.val) +
        (X : ℝ[X]) ^ (free m i + rows m * H m i) *
          ∑ d : Fin (R m i + 1 - (free m i + rows m * H m i)),
            C (v (ParamIdx.top ⟨free m i + rows m * H m i + d.val, by omega⟩)) * (X : ℝ[X]) ^ d.val := by
    intro v hv
    dsimp only [outPoly]
    obtain ⟨bsub, hbsub⟩ := s4a.baseSub_const
    have htan_sub : tangent s4a.baseSub v = 0 := by rw [hbsub]; exact tangent_liftP _ _
    have htan_row : tangent rowSum v =
        ∑ c : Fin (S m), ∑ l : Fin (repeats m i),
          C (η ^ (R m i - zStart m i c ⟨0, Nat.zero_lt_succ _⟩ l.val)) *
          (X : ℝ[X]) ^ (zStart m i c (Fin.last (tail m)) l.val) *
          tangent (finalSide m i spec α β c l) v := by
      dsimp only [rowSum]; rw [tangent_sum]
      simp_rw [s3a.rowPoly_tan _ v hv]
      rw [← Finset.sum_biUnion]
      · have huniv : (Finset.univ.biUnion fun y : Fin (rows m) =>
            Finset.univ.filter fun c : Fin (S m) => rowOf m i c (Fin.last (tail m)) = y) = Finset.univ := by
          ext c; simp
        rw [huniv]
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro c hc1 hc2
        exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
    have htan_gap : tangent s4b.gapPoly v =
        ∑ y : Fin (rows m), ∑ l : Fin (repeats m i),
          (X : ℝ[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) *
          ∑ d : Fin (rowLength m i - rowTotalLoad m i y),
            C (v (ParamIdx.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩)) * (X : ℝ[X]) ^ d.val := by
      rw [s4b.gapPoly_eq, tangent_sum]
      refine Finset.sum_congr rfl fun y _ => by
        rw [tangent_sum]; refine Finset.sum_congr rfl fun l _ => by
          have hpow : (X : (Param (ParamIdx m i spec))[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) =
              ((X : ℝ[X]) ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y)).map MvPolynomial.C := by
            rw [Polynomial.map_pow, Polynomial.map_X]
          rw [hpow, tangent_fixed_mul _ _, tangent_sum]
          congr 1; refine Finset.sum_congr rfl fun d _ => by
            rw [← smul_eq_C_mul, tangent_smul_X, baseVal_X_pow]
    have htan_top : tangent s4b.topPoly v =
        (X : ℝ[X]) ^ (free m i + rows m * H m i) *
          ∑ d : Fin (R m i + 1 - (free m i + rows m * H m i)),
            C (v (ParamIdx.top ⟨free m i + rows m * H m i + d.val, by omega⟩)) * (X : ℝ[X]) ^ d.val := by
      have hpow : (X : (Param (ParamIdx m i spec))[X]) ^ (free m i + rows m * H m i) =
          ((X : ℝ[X]) ^ (free m i + rows m * H m i)).map MvPolynomial.C := by
        rw [Polynomial.map_pow, Polynomial.map_X]
      rw [s4b.topPoly_eq, hpow, tangent_fixed_mul _ _, tangent_sum]
      congr 1; refine Finset.sum_congr rfl fun d _ => by
        rw [← smul_eq_C_mul, tangent_smul_X, baseVal_X_pow]
    rw [tangent_add, tangent_add, sub_eq_add_neg, tangent_add, tangent_add,
        tangent_neg, htan_sub, neg_zero, add_zero, htan_row, s3b.freePoly_tan v hv,
        htan_gap, htan_top]
  exact ⟨{
    gates := totalGates
    gates_le := hgates_le
    poly := outPoly
    run := hsched
    poly_deg := hout_deg
    poly_base := hout_base
    poly_tan := hout_tan
  }⟩

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
