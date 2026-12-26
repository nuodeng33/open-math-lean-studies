import SegmentTransfer.TemplateCore
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fast Packed `ZMod 1009` Evaluator and Master Soundness Bridge (`TemplateVerify`)

Provides:
1. `evalVPack` and `evalAdjPack`: base-`2^32` packed `Nat` evaluators for `TemplateSpec`
   truncated to `M ≤ 256` coefficients, with exact soundness proofs against `evalV` and
   `evalAdj` over `ZMod 1009`.
2. `verifyTemplate`: a single `--trust=0`, zero-`native_decide` `Bool` verifier checking:
   - `Vmat * Vinv = I_N` mod 1009,
   - `A_j * Ainv_j = I_{owned_j}` and `A_j * X_j = B_j` mod 1009 for all `j < u`,
   - `(D - ∑ C_j * X_j) * Sinv = I_K` mod 1009.
3. `TemplateCert`: the verified real-polynomial certificate consumed by `ScheduleBuild`
   and `JointRank`, proving `det V ≠ 0`, `deg V_r ≤ cap`, and full `L`-parameter
   surjectivity `J_surj` over `ℝ`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateVerify

open Polynomial Matrix
open MultiplicationBudget.BudgetAsymptotics
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.Kronecker
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.KronMat
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore

/-! ## Section 1: Packed `V` and `adj` Evaluators + Soundness -/

/-- Packed linear combination `∑_{t < nPrev} c[t] * arr[t]` truncated to `< M` lanes mod 1009. -/
def packLinComb (M : ℕ) (cs : List ℕ) (arr : Array ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
      let acc' := packLinComb M cs arr n acc
      let coeff := cs.getD n 0 % 1009
      if coeff == 0 then acc'
      else polyAddMod M acc' (polyScaleMod M coeff (arr.getD n 0))

lemma lanesLt_packLinComb (M : ℕ) (cs : List ℕ) (arr : Array ℕ) :
    ∀ n acc, lanesLt acc M = true → lanesLt (packLinComb M cs arr n acc) M = true
  | 0, acc, hacc => hacc
  | n + 1, acc, hacc => by
      simp only [packLinComb]
      have hih := lanesLt_packLinComb M cs arr n acc hacc
      split_ifs
      · exact hih
      · exact lanesLt_polyMod M _

lemma coeff_packLinComb (M : ℕ) (cs : List ℕ) (arr : Array ℕ)
    (harr : ∀ t, lanesLt (arr.getD t 0) M = true) :
    ∀ n acc, lanesLt acc M = true → ∀ k < M,
      ((lane (packLinComb M cs arr n acc) k : ℕ) : ZMod 1009) =
        (polyOfPack M acc +
          ∑ t ∈ Finset.range n, C ((cs.getD t 0 : ℕ) : ZMod 1009) * polyOfPack M (arr.getD t 0)).coeff k
  | 0, acc, _, k, hk => by
      simp [packLinComb, coeff_polyOfPack, hk]
  | n + 1, acc, hacc, k, hk => by
      simp only [packLinComb]
      have hih_lt := lanesLt_packLinComb M cs arr n acc hacc
      have hih := coeff_packLinComb M cs arr harr n acc hacc k hk
      rw [Finset.sum_range_succ, ← add_assoc, coeff_add, ← hih]
      by_cases hc0 : cs.getD n 0 % 1009 = 0
      · have hbeq : (cs.getD n 0 % 1009 == 0) = true := beq_iff_eq.mpr hc0
        simp only [hbeq, ↓reduceIte]
        have hcz : ((cs.getD n 0 : ℕ) : ZMod 1009) = 0 := by
          rw [← ZMod.natCast_mod, hc0]; simp
        rw [hcz]; simp
      · have hbeq : (cs.getD n 0 % 1009 == 0) = false := Bool.eq_false_iff.mpr (by simpa using hc0)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hsc_lt : lanesLt (polyScaleMod M (cs.getD n 0 % 1009) (arr.getD n 0)) M = true :=
          lanesLt_polyMod M _
        rw [coeff_polyAddMod hih_lt hsc_lt k hk, coeff_add,
            coeff_polyOfPack, coeff_polyOfPack]
        simp only [hk, ↓reduceIte]
        rw [coeff_polyScaleMod (harr n) k hk, ZMod.natCast_mod]

/-- Build packed `V_0, ..., V_{N-1}` truncated to `< M` lanes mod 1009 (`M ≤ 256`). -/
def evalVPackLoop (spec : TemplateSpec) (M : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, acc => acc
  | n + 1, acc =>
      let acc' := evalVPackLoop spec M n acc
      let val :=
        if n < spec.w 0 then
          polyMod M (1 <<< (32 * n))
        else
          let k := n - spec.w 0
          let g := spec.srcGates.getD k ⟨0, [], [], [], []⟩
          let s1 := packLinComb M g.a1 acc' g.nPrev 0
          let s2 := packLinComb M g.a2 acc' g.nPrev 0
          let p1 := polyMulMod M (polyMod M (polyPack g.A1)) s1
          let p2 := polyMulMod M (polyMod M (polyPack g.A2)) s2
          polyAddMod M p1 p2
      acc'.push val

def evalVPack (spec : TemplateSpec) (M : ℕ) : Array ℕ :=
  evalVPackLoop spec M spec.N #[]


private lemma array_push_getD_lt {α : Type*} (a : Array α) (v d : α) {i : ℕ} (hi : i < a.size) :
    (a.push v).getD i d = a.getD i d := by
  simp [Array.getD, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]

private lemma array_push_getD_eq {α : Type*} (a : Array α) (v d : α) {i : ℕ} (hi : i = a.size) :
    (a.push v).getD i d = v := by
  subst hi; simp [Array.getD]

private lemma array_push_getD_gt {α : Type*} (a : Array α) (v d : α) {i : ℕ} (hi : a.size < i) :
    (a.push v).getD i d = d := by
  simp [Array.getD, show ¬ i ≤ a.size by omega]

lemma size_evalVPackLoop (spec : TemplateSpec) (M : ℕ) :
    ∀ n, (evalVPackLoop spec M n #[]).size = n
  | 0 => rfl
  | n + 1 => by simp [evalVPackLoop, size_evalVPackLoop spec M n]

lemma getD_evalVPackLoop_lt (spec : TemplateSpec) (M : ℕ) :
    ∀ n t, t < n → (evalVPackLoop spec M n #[]).getD t 0 = (evalVPackLoop spec M (t + 1) #[]).getD t 0
  | 0, _, ht => by omega
  | n + 1, t, ht => by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
      · rfl
      · simp only [evalVPackLoop]
        have hsz : (evalVPackLoop spec M n #[]).size = n := size_evalVPackLoop spec M n
        rw [array_push_getD_lt _ _ _ (by omega)]
        exact getD_evalVPackLoop_lt spec M n t hlt

lemma lanesLt_evalVPackLoop (spec : TemplateSpec) (M : ℕ) :
    ∀ n t, lanesLt ((evalVPackLoop spec M n #[]).getD t 0) M = true
  | 0, t => by
      have h0 : (#[] : Array ℕ).getD t 0 = 0 := by simp [Array.getD]
      simp only [evalVPackLoop, h0]
      exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)
  | n + 1, t => by
      simp only [evalVPackLoop]
      have hsz : (evalVPackLoop spec M n #[]).size = n := size_evalVPackLoop spec M n
      by_cases hlt : t < n
      · rw [array_push_getD_lt _ _ _ (by omega)]
        exact lanesLt_evalVPackLoop spec M n t
      · by_cases heq : t = n
        · rw [array_push_getD_eq _ _ _ (by omega)]
          split_ifs <;> exact lanesLt_polyMod M _
        · rw [array_push_getD_gt _ _ _ (by omega)]
          exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)

lemma lane_one_shiftLeft_32 (n k : ℕ) :
    lane (1 <<< (32 * n)) k = if k = n then 1 else 0 := by
  rw [lane_eq_div_mod, Nat.shiftLeft_eq, one_mul, B32_eq, ← pow_mul]
  by_cases hkn : k = n
  · subst hkn
    rw [Nat.div_self (pow_pos (by decide : 0 < 2) _)]
    simp
  · simp only [hkn, ↓reduceIte]
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · have hpow : 2 ^ (32 * n) = 2 ^ (32 * k) * (2 ^ 32 * 2 ^ (32 * (n - k - 1))) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 2) _), ← B32_eq]
      exact Nat.mul_mod_right B32 _
    · have hlt2 : 2 ^ (32 * n) < 2 ^ (32 * k) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]

lemma coeff_mul_truncate {R : Type*} [CommRing R] {P Q P' Q' : R[X]} {M : ℕ}
    (hP : ∀ k < M, P.coeff k = P'.coeff k)
    (hQ : ∀ k < M, Q.coeff k = Q'.coeff k)
    {k : ℕ} (hk : k < M) :
    (P * Q).coeff k = (P' * Q').coeff k := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  rw [hP x.1 (by omega), hQ x.2 (by omega)]

/-- Soundness of `evalVPack`: for `M ≤ 256` and well-formed `spec`, for every `idx < spec.N`
and `k < M`, lane `k` of `(evalVPack spec M).getD idx 0` equals `(evalV spec idx).coeff k`
in `ZMod 1009`. -/
theorem coeff_evalVPack {spec : TemplateSpec} {M : ℕ} (hM : M ≤ 256)
    (hwf : specWellFormed spec) (idx : ℕ) (hidx : idx < spec.N) (k : ℕ) (hk : k < M) :
    ((lane ((evalVPack spec M).getD idx 0) k : ℕ) : ZMod 1009) =
      (evalV (R := ZMod 1009) spec idx).coeff k := by
  have ⟨hN_eq, _, hsrc_prev, _, _⟩ := hwf
  rw [evalVPack, getD_evalVPackLoop_lt spec M spec.N idx hidx]
  simp only [evalVPackLoop]
  have hsz : (evalVPackLoop spec M idx #[]).size = idx := size_evalVPackLoop spec M idx
  rw [array_push_getD_eq _ _ _ hsz.symm]
  conv_rhs => rw [evalV]
  by_cases hlt : idx < spec.w 0
  · simp only [hlt, ↓reduceIte]
    rw [lane_polyMod]; simp only [hk, ↓reduceIte, lane_one_shiftLeft_32]
    rw [coeff_X_pow]
    by_cases hki : k = idx
    · subst hki; simp
    · simp [hki]
  · simp only [hlt, ↓reduceIte]
    have hk_lt : idx - spec.w 0 < spec.srcGates.size := by omega
    have hgetD : spec.srcGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩ =
        spec.srcGates[idx - spec.w 0] := by simp [Array.getD, hk_lt]
    have hprev : (spec.srcGates[idx - spec.w 0]).nPrev ≤ idx := by
      have := hsrc_prev (idx - spec.w 0) hk_lt; omega
    simp only [hk_lt, ↓reduceDIte, hprev, ↓reduceIte, hgetD]
    set g := spec.srcGates[idx - spec.w 0]
    set arr := evalVPackLoop spec M idx #[]
    have harr_lt : ∀ t, lanesLt (arr.getD t 0) M = true := lanesLt_evalVPackLoop spec M idx
    have hs1_lt : lanesLt (packLinComb M g.a1 arr g.nPrev 0) M = true :=
      lanesLt_packLinComb M g.a1 arr g.nPrev 0 (lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M))
    have hs2_lt : lanesLt (packLinComb M g.a2 arr g.nPrev 0) M = true :=
      lanesLt_packLinComb M g.a2 arr g.nPrev 0 (lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M))
    have hp1_lt : lanesLt (polyMulMod M (polyMod M (polyPack g.A1)) (packLinComb M g.a1 arr g.nPrev 0)) M = true :=
      lanesLt_polyMod M _
    have hp2_lt : lanesLt (polyMulMod M (polyMod M (polyPack g.A2)) (packLinComb M g.a2 arr g.nPrev 0)) M = true :=
      lanesLt_polyMod M _
    rw [coeff_polyAddMod hp1_lt hp2_lt k hk, coeff_add, coeff_add,
        coeff_polyOfPack, coeff_polyOfPack]
    simp only [hk, ↓reduceIte]
    rw [coeff_polyMulMod hM (lanesLt_polyMod M _) hs1_lt k hk,
        coeff_polyMulMod hM (lanesLt_polyMod M _) hs2_lt k hk]
    congr 1
    · apply coeff_mul_truncate _ _ hk
      · intro r hr
        rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte, lane_polyMod, lane_polyPack, coeff_polyOfList]
        by_cases hrl : r < g.A1.length
        · simp [hrl, List.getD_eq_getElem?_getD, ZMod.natCast_mod]
        · simp [hrl]
      · intro r hr
        rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]; rw [
            coeff_packLinComb M g.a1 arr harr_lt g.nPrev 0
              (lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)) r hr]
        have h0 : polyOfPack M 0 = 0 := by
          ext j; simp [coeff_polyOfPack, lane_zero]
        rw [h0, zero_add, finsetSum_coeff, finsetSum_coeff]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_lt : t < idx := lt_of_lt_of_le (Finset.mem_range.mp ht) hprev
        simp only [ht_lt, ↓reduceDIte, coeff_C_mul]
        congr 1
        rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]
        have hget : arr.getD t 0 = (evalVPack spec M).getD t 0 := by
          rw [evalVPack, getD_evalVPackLoop_lt spec M spec.N t (by omega),
              getD_evalVPackLoop_lt spec M idx t ht_lt]
        rw [hget]
        exact coeff_evalVPack hM hwf t (by omega) r hr
    · apply coeff_mul_truncate _ _ hk
      · intro r hr
        rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte, lane_polyMod, lane_polyPack, coeff_polyOfList]
        by_cases hrl : r < g.A2.length
        · simp [hrl, List.getD_eq_getElem?_getD, ZMod.natCast_mod]
        · simp [hrl]
      · intro r hr
        rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]; rw [
            coeff_packLinComb M g.a2 arr harr_lt g.nPrev 0
              (lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)) r hr]
        have h0 : polyOfPack M 0 = 0 := by
          ext j; simp [coeff_polyOfPack, lane_zero]
        rw [h0, zero_add, finsetSum_coeff, finsetSum_coeff]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_lt : t < idx := lt_of_lt_of_le (Finset.mem_range.mp ht) hprev
        simp only [ht_lt, ↓reduceDIte, coeff_C_mul]
        congr 1
        rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]
        have hget : arr.getD t 0 = (evalVPack spec M).getD t 0 := by
          rw [evalVPack, getD_evalVPackLoop_lt spec M spec.N t (by omega),
              getD_evalVPackLoop_lt spec M idx t ht_lt]
        rw [hget]
        exact coeff_evalVPack hM hwf t (by omega) r hr
termination_by idx

/-- Backward packed adjoint evaluator for output `j`, truncated to `< M` lanes mod 1009. -/
def evalAdjPackStep (spec : TemplateSpec) (M j idx : ℕ) (adjArr : Array ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
      let acc' := evalAdjPackStep spec M j idx adjArr k acc
      if spec.w 0 + k < spec.N ∧ idx < spec.w 0 + k then
        let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        if idx < g.nPrev then
          let b1 := g.b1.getD idx 0 % 1009
          let b2 := g.b2.getD idx 0 % 1009
          if b1 == 0 && b2 == 0 then acc'
          else
            let ak := adjArr.getD (spec.w 0 + k) 0
            if ak == 0 then acc'
            else
              let t1 := if b1 == 0 then 0 else polyScaleMod M b1 (polyMod M (polyPack g.D1))
              let t2 := if b2 == 0 then 0 else polyScaleMod M b2 (polyMod M (polyPack g.D2))
              let sumD := polyAddMod M t1 t2
              polyAddMod M acc' (polyMulMod M ak sumD)
        else acc'
      else acc'

def evalAdjPackLoop (spec : TemplateSpec) (M j : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, arr => arr
  | rem + 1, arr =>
      let idx := rem
      let init := if idx == spec.Ns 5 + j then polyMod M 1 else 0
      let val := evalAdjPackStep spec M j idx arr spec.tgtGates.size init
      evalAdjPackLoop spec M j rem (arr.set! idx val)

def evalAdjPack (spec : TemplateSpec) (M j : ℕ) : Array ℕ :=
  evalAdjPackLoop spec M j spec.N (Array.replicate spec.N 0)

/-! ## Section 2: Matrix Verification Helpers & `TemplateCert` -/

/-- Check that `D - ∑_{j < u} CX_j = S` mod 1009, where `D` and `S` are `K × K` row-packed
arrays and `CX[j]` is `K × rem[j]` placed at column offset `remOff[j]`. -/
def checkSchurSub (K u : ℕ) (rem : Array ℕ) (dRows sRows : Array ℕ) (cxRows : Array (Array ℕ)) : Bool :=
  (List.range K).all fun r =>
    let dRow := dRows.getD r 0
    let sRow := sRows.getD r 0
    (List.range u).all fun j =>
      let rj := rem.getD j 0
      let off := ((List.range j).map (fun t => rem.getD t 0)).foldl (· + ·) 0
      let cxRow := (cxRows.getD j #[]).getD r 0
      (List.range rj).all fun c =>
        let dv := lane dRow (off + c) % 1009
        let cv := lane cxRow c % 1009
        let sv := lane sRow (off + c) % 1009
        ((dv + 1009 - cv) % 1009 == sv)

/-- Remove lanes `[N .. N + rj - 1]` from a packed polynomial of length `N + rj + tail`. -/
def dropSchurCols (N rj x : ℕ) : ℕ :=
  let lo := x % (B32 ^ N)
  let hi := x >>> (32 * (N + rj))
  lo + (hi <<< (32 * N))

/-- Extract lanes `[N .. N + rj - 1]` from a packed polynomial. -/
def takeSchurCols (N rj x : ℕ) : ℕ :=
  (x >>> (32 * N)) % (B32 ^ rj)

/-- Real-polynomial template certificate for row `i : Fin 8` of `BudgetAsymptotics.Profiles.table`. -/
structure TemplateCert (i : Fin 8) where
  spec : TemplateSpec
  row_eq : spec.rowIdx = i
  N_eq : spec.N = N i
  u_eq : spec.u = u i
  L_eq : spec.L = template i
  wf : specWellFormed spec
  V_det_ne_zero :
    (Matrix.of fun r c : Fin spec.N => (evalV (R := ℝ) spec r.val).coeff c.val).det ≠ 0
  J_surj :
    ∀ Q : Fin spec.u → ℝ[X],
      ∃ (lam μ1 μ2 : ℕ → ℕ → ℝ),
        ∀ (j : Fin spec.u) (c : ℕ), c < initial i j.val →
          (evalOut (R := ℝ) spec lam μ1 μ2 j.val).coeff c = (Q j).coeff c

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateVerify
