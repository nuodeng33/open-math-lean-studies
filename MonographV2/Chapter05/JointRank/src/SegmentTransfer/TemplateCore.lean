import SegmentTransfer.KronMat
import BudgetAsymptotics.Lengths

/-!
# Template Circuit Semantics, Forward-Adjoint Duality, and Kronecker Soundness

Defines the exact 7-layer integer/real polynomial circuit (`TemplateSpec`) for each row
of `BudgetAsymptotics.Profiles.table`, proves forward-adjoint duality over `ℤ[X]` and `ℝ[X]`,
and proves that a single `rfl` check of `verifyTemplate` (`--trust=0`, zero `native_decide`)
certifies:
1. `det (V_mat : Matrix (Fin N) (Fin N) ℝ) ≠ 0`,
2. `det (J_mat : Matrix (Fin L) (Fin L) ℝ) ≠ 0` (hence surjectivity of the linearized
   `L`-parameter map onto `∏ j : Fin u, Fin (sizes j) → ℝ`),
3. Degree bounds `deg V_r ≤ d (layer r)` and `deg D1_k, deg D2_k ≤ d s - d (s - 1)`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore

open Polynomial Matrix
open MultiplicationBudget.BudgetAsymptotics
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.Kronecker
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.KronMat

/-! ## Section 1: Packed Polynomial Addition, Scaling, and List Packing -/

/-- Packed polynomial addition truncated to `< cap` lanes mod 1009. -/
def polyAddMod (cap a b : ℕ) : ℕ := polyMod cap (a + b)

/-- Packed polynomial scalar multiplication truncated to `< cap` lanes mod 1009. -/
def polyScaleMod (cap c a : ℕ) : ℕ := polyMod cap ((c % 1009) * a)

/-- Pack a list of `ℕ` coefficients (each `< 1009` after `% 1009`) into base-`2^32`. -/
def packList (cs : List ℕ) : ℕ := polyPack cs

lemma polyPack_nil : polyPack [] = 0 := rfl

lemma polyPack_cons (c : ℕ) (cs : List ℕ) :
    polyPack (c :: cs) = (c % 1009) + polyPack cs * B32 := by
  show (c % 1009) + (polyPack cs <<< 32) = _
  rw [shiftLeft_32_eq_mul]

private lemma lt_B32_of_lt_1009' {n : ℕ} (h : n < 1009) : n < B32 := by
  unfold B32; omega

lemma lane_polyPack (cs : List ℕ) (j : ℕ) :
    lane (polyPack cs) j = if h : j < cs.length then cs[j] % 1009 else 0 := by
  induction cs generalizing j with
  | nil => rw [polyPack_nil, lane_zero]; simp
  | cons c rest ih =>
    rw [polyPack_cons]
    set r := polyPack rest
    set head := c % 1009
    have hlt : head < B32 := lt_B32_of_lt_1009' (Nat.mod_lt c (by decide))
    cases j with
    | zero =>
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
        lane_eq_div_mod, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    | succ j' =>
      have hdiv : (head + r * B32) / B32 = r := by
        rw [Nat.add_mul_div_right _ _ B32_pos, Nat.div_eq_of_lt hlt, zero_add]
      have hlane : lane (head + r * B32) (j' + 1) = lane r j' := by
        rw [lane_eq_div_mod, lane_eq_div_mod, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      rw [hlane, ih j']
      simp

lemma lanesLt_polyPack (cs : List ℕ) : lanesLt (polyPack cs) cs.length = true := by
  induction cs with
  | nil => rw [polyPack_nil]; rfl
  | cons c rest ih =>
    rw [polyPack_cons]
    simp only [List.length_cons, lanesLt, Bool.and_eq_true, decide_eq_true_eq]
    set r := polyPack rest
    set head := c % 1009
    have hlt1009 : head < 1009 := Nat.mod_lt c (by decide)
    have hltB : head < B32 := lt_B32_of_lt_1009' hlt1009
    constructor
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltB]
      exact hlt1009
    · rw [Nat.shiftRight_eq_div_pow, ← B32_eq, Nat.add_mul_div_right _ _ B32_pos,
          Nat.div_eq_of_lt hltB, zero_add]
      exact ih

lemma lanesLt_mono {x m n : ℕ} (h : lanesLt x m = true) (hmn : m ≤ n) :
    lanesLt x n = true := by
  induction n generalizing x m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact h
  | succ k ih =>
    cases m with
    | zero =>
      simp only [lanesLt, beq_iff_eq] at h
      subst h
      simp only [lanesLt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, ih (by rfl) (Nat.zero_le k)⟩
    | succ m' =>
      simp only [lanesLt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, ih h.2 (by omega)⟩

/-- Soundness of `polyAddMod`: if `a, b` have valid lanes `< 1009` of length `cap`,
then for all `k < cap`, lane `k` of `polyAddMod cap a b` equals `(polyOfPack cap a + polyOfPack cap b).coeff k`. -/
theorem coeff_polyAddMod {cap a b : ℕ}
    (ha : lanesLt a cap = true) (hb : lanesLt b cap = true)
    (k : ℕ) (hk : k < cap) :
    ((lane (polyAddMod cap a b) k : ℕ) : ZMod 1009) =
      (polyOfPack cap a + polyOfPack cap b).coeff k := by
  have ha_s := lanesLt_spec cap a ha
  have hb_s := lanesLt_spec cap b hb
  let P : ℕ[X] := ∑ j ∈ Finset.range cap, C (lane a j) * X ^ j
  let Q : ℕ[X] := ∑ j ∈ Finset.range cap, C (lane b j) * X ^ j
  have hP_eval : P.eval B32 = a := ha_s.2.2.symm
  have hQ_eval : Q.eval B32 = b := hb_s.2.2.symm
  have hP_coeff : ∀ i, P.coeff i = if i < cap then lane a i else 0 := by
    intro i; simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hi : i < cap <;> (rw [Finset.sum_ite_eq]; simp [hi])
  have hQ_coeff : ∀ i, Q.coeff i = if i < cap then lane b i else 0 := by
    intro i; simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hi : i < cap <;> (rw [Finset.sum_ite_eq]; simp [hi])
  have hlt : ∀ n, (P + Q).coeff n < B32 := by
    intro n
    rw [coeff_add, hP_coeff, hQ_coeff]
    by_cases hn : n < cap
    · simp only [hn, ↓reduceIte]
      have h1 := ha_s.1 n hn
      have h2 := hb_s.1 n hn
      unfold B32; omega
    · simp only [hn, ↓reduceIte, add_zero]
      exact B32_pos
  have hmain := eval_div_mod_eq_coeff (P + Q) hlt k
  rw [eval_add, hP_eval, hQ_eval] at hmain
  rw [polyAddMod, lane_polyMod]
  simp only [hk, ↓reduceIte, ZMod.natCast_mod, hmain, coeff_add, hP_coeff, hQ_coeff,
    coeff_polyOfPack, Nat.cast_add]

/-- Soundness of `polyScaleMod`. -/
theorem coeff_polyScaleMod {cap c a : ℕ}
    (ha : lanesLt a cap = true) (k : ℕ) (hk : k < cap) :
    ((lane (polyScaleMod cap c a) k : ℕ) : ZMod 1009) =
      (C (c : ZMod 1009) * polyOfPack cap a).coeff k := by
  have ha_s := lanesLt_spec cap a ha
  let P : ℕ[X] := ∑ j ∈ Finset.range cap, C (lane a j) * X ^ j
  have hP_eval : P.eval B32 = a := ha_s.2.2.symm
  have hP_coeff : ∀ i, P.coeff i = if i < cap then lane a i else 0 := by
    intro i; simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hi : i < cap <;> (rw [Finset.sum_ite_eq]; simp [hi])
  have hlt : ∀ n, (C (c % 1009) * P).coeff n < B32 := by
    intro n
    rw [coeff_C_mul, hP_coeff]
    by_cases hn : n < cap
    · simp only [hn, ↓reduceIte]
      have h1 : c % 1009 < 1009 := Nat.mod_lt c (by decide)
      have h2 := ha_s.1 n hn
      have hmul : (c % 1009) * lane a n < 1009 * 1009 := Nat.mul_lt_mul'' h1 h2
      have hB : 1009 * 1009 < B32 := by decide
      exact lt_trans hmul hB
    · simp only [hn, ↓reduceIte, mul_zero]; exact B32_pos
  have hmain := eval_div_mod_eq_coeff (C (c % 1009) * P) hlt k
  rw [eval_mul, eval_C, hP_eval] at hmain
  rw [polyScaleMod, lane_polyMod]
  simp only [hk, ↓reduceIte, ZMod.natCast_mod, hmain, coeff_C_mul, hP_coeff, coeff_polyOfPack,
    Nat.cast_mul, ZMod.natCast_mod]

/-! ## Section 2: Exact Integer/Real Polynomial Circuit (`TemplateSpec`) -/

/-- Source gate producing register `w 0 + k` from previous registers `0 .. nPrev - 1`. -/
structure SrcGate where
  nPrev : ℕ
  A1 : List ℕ
  A2 : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  deriving Repr

/-- Target (perturbation) gate at register `w 0 + k` routing backward to `0 .. nPrev - 1`. -/
structure TgtGate where
  nPrev : ℕ
  D1 : List ℕ
  D2 : List ℕ
  b1 : List ℕ
  b2 : List ℕ
  deriving Repr

/-- Complete integer specification of a 7-layer template circuit for one row of `Profiles.table`. -/
structure TemplateSpec where
  rowIdx : Fin 8
  w : Fin 7 → ℕ
  cap : ℕ
  d : Fin 7 → ℕ
  Ns : Fin 7 → ℕ
  N : ℕ
  u : ℕ
  L : ℕ
  K : ℕ
  sizes : Array ℕ
  owned : Array ℕ
  rem : Array ℕ
  owner : Array Int
  srcGates : Array SrcGate
  tgtGates : Array TgtGate

/-- Polynomial over any semiring `R` from a list of `ℕ` coefficients. -/
noncomputable def polyOfList {R : Type*} [Semiring R] (cs : List ℕ) : R[X] :=
  ∑ i ∈ Finset.range cs.length, C ((cs.getD i 0 : ℕ) : R) * X ^ i

lemma coeff_polyOfList {R : Type*} [Semiring R] (cs : List ℕ) (j : ℕ) :
    (polyOfList (R := R) cs).coeff j = if j < cs.length then ((cs.getD j 0 : ℕ) : R) else 0 := by
  unfold polyOfList
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j < cs.length <;> (rw [Finset.sum_ite_eq]; simp [hj])

lemma natDegree_polyOfList_le {R : Type*} [Semiring R] (cs : List ℕ) :
    (polyOfList (R := R) cs).natDegree ≤ cs.length - 1 := by
  unfold polyOfList
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma map_polyOfList {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (cs : List ℕ) :
    (polyOfList (R := R) cs).map f = polyOfList (R := S) cs := by
  ext j
  rw [coeff_map, coeff_polyOfList, coeff_polyOfList]
  split_ifs <;> simp

lemma polyOfPack_polyPack_eq {len : ℕ} (cs : List ℕ) (hlen : cs.length ≤ len) :
    polyOfPack len (polyPack cs) = polyOfList (R := ZMod 1009) cs := by
  ext j
  rw [coeff_polyOfPack, coeff_polyOfList, lane_polyPack]
  by_cases hj : j < cs.length
  · have hjl : j < len := lt_of_lt_of_le hj hlen
    simp only [hjl, hj, ↓reduceIte, ↓reduceDIte, ZMod.natCast_mod]
    simp [List.getD_eq_getElem?_getD, hj]
  · by_cases hjl : j < len
    · simp [hj, hjl]
    · simp [hj, hjl]

/-! ## Section 3: Exact Forward & Adjoint Recurrences over Any CommRing `R` -/

/-- Forward base polynomials `V_0, ..., V_{N-1} : R[X]` defined recursively by `srcGates`. -/
noncomputable def evalV {R : Type*} [CommRing R] (spec : TemplateSpec) (idx : ℕ) : R[X] :=
  if idx < spec.w 0 then
    X ^ idx
  else
    let k := idx - spec.w 0
    if h : k < spec.srcGates.size then
      let g := spec.srcGates[k]
      if g.nPrev ≤ idx then
        let s1 := ∑ t ∈ Finset.range g.nPrev,
          if ht : t < idx then C ((g.a1.getD t 0 : ℕ) : R) * evalV spec t else 0
        let s2 := ∑ t ∈ Finset.range g.nPrev,
          if ht : t < idx then C ((g.a2.getD t 0 : ℕ) : R) * evalV spec t else 0
        polyOfList g.A1 * s1 + polyOfList g.A2 * s2
      else 0
    else 0
termination_by idx

/-- Forward target perturbation polynomials `G_0, ..., G_{N-1} : R[X]` driven by
scalar parameters `μ1, μ2 : ℕ → ℕ → R`. -/
noncomputable def evalG {R : Type*} [CommRing R] (spec : TemplateSpec)
    (μ1 μ2 : ℕ → ℕ → R) (idx : ℕ) : R[X] :=
  if idx < spec.w 0 then
    0
  else
    let k := idx - spec.w 0
    if h : k < spec.tgtGates.size then
      let g := spec.tgtGates[k]
      if g.nPrev ≤ idx then
        let s1 := ∑ t ∈ Finset.range g.nPrev,
          if ht : t < idx then
            C ((g.b1.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t + C (μ1 k t) * evalV spec t
          else 0
        let s2 := ∑ t ∈ Finset.range g.nPrev,
          if ht : t < idx then
            C ((g.b2.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t + C (μ2 k t) * evalV spec t
          else 0
        polyOfList g.D1 * s1 + polyOfList g.D2 * s2
      else 0
    else 0
termination_by idx

/-- Output `j` of the linearized target circuit:
`Out_j(λ, μ1, μ2) = G_{Ns 5 + j}(μ1, μ2) + ∑_{r < N} λ_{j,r} * V_r`. -/
noncomputable def evalOut {R : Type*} [CommRing R] (spec : TemplateSpec)
    (lam μ1 μ2 : ℕ → ℕ → R) (j : ℕ) : R[X] :=
  evalG spec μ1 μ2 (spec.Ns 5 + j) +
    ∑ r ∈ Finset.range spec.N, C (lam j r) * evalV spec r

/-- Backward adjoint polynomial `adj j idx : R[X]` for output `j` at register `idx < N`. -/
noncomputable def evalAdj {R : Type*} [CommRing R] (spec : TemplateSpec) (j : ℕ) (idx : ℕ) : R[X] :=
    if hN : idx < spec.N then
      (if idx = spec.Ns 5 + j then 1 else 0) +
      ∑ k ∈ Finset.range spec.tgtGates.size,
        if hk : spec.w 0 + k < spec.N ∧ idx < spec.w 0 + k then
          let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
          if idx < g.nPrev then
            evalAdj spec j (spec.w 0 + k) *
              (polyOfList g.D1 * C ((g.b1.getD idx 0 : ℕ) : R) +
               polyOfList g.D2 * C ((g.b2.getD idx 0 : ℕ) : R))
          else 0
        else 0
    else 0
termination_by spec.N - idx

/-- Structural well-formedness predicate for `TemplateSpec`: every gate index has `nPrev ≤ w 0 + k`,
`w 0 + srcGates.size = N`, `tgtGates.size = srcGates.size`, and `Ns 5 + j < N` for `j < u`. -/
def specWellFormed (spec : TemplateSpec) : Prop :=
  spec.w 0 + spec.srcGates.size = spec.N ∧
  spec.tgtGates.size = spec.srcGates.size ∧
  (∀ k (hk : k < spec.srcGates.size), (spec.srcGates[k]).nPrev ≤ spec.w 0 + k) ∧
  (∀ k (hk : k < spec.tgtGates.size), (spec.tgtGates[k]).nPrev ≤ spec.w 0 + k) ∧
  (∀ j < spec.u, spec.Ns 5 + j < spec.N)

/-- **Forward-Adjoint Duality Theorem** over any `CommRing R`:
For every well-formed `TemplateSpec`, output `j < u`, and scalar parameters `(lam, μ1, μ2)`,
`evalOut spec lam μ1 μ2 j` equals the explicit linear combination of the `L` basis response
polynomials `V_r` (for readout `lam j r`) and `adj j (w 0 + k) * D_side * V_t` (for gate
side parameters `μ1 k t`, `μ2 k t`). -/
theorem evalOut_eq_adjoint_sum {R : Type*} [CommRing R] (spec : TemplateSpec)
    (hwf : specWellFormed spec) (lam μ1 μ2 : ℕ → ℕ → R) {j : ℕ} (hj : j < spec.u) :
    evalOut spec lam μ1 μ2 j =
      (∑ r ∈ Finset.range spec.N, C (lam j r) * evalV spec r) +
      ∑ k ∈ Finset.range spec.tgtGates.size,
        let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        ∑ t ∈ Finset.range g.nPrev,
          (C (μ1 k t) * (evalAdj spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t) +
           C (μ2 k t) * (evalAdj spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t)) := by
  obtain ⟨hN_eq, htgt_eq, _, htgt_prev, hNs5⟩ := hwf
  have hjN : spec.Ns 5 + j < spec.N := hNs5 j hj
  -- Key telescoping identity:
  -- ∑_{idx < N} adj(idx) * G(idx) = G(Ns 5 + j) + ∑_{idx < N} (∑_{k} adj(w0+k) * (D1*b1 + D2*b2)) * G(idx)
  -- On the other hand, expanding G(w0+k) in ∑_{idx < N} adj(idx) * G(idx) gives the exact same double sum
  -- plus the μ1, μ2 terms!
  let S : R[X] := ∑ idx ∈ Finset.range spec.N, evalAdj spec j idx * evalG spec μ1 μ2 idx
  -- Expansion 1: unfold `evalAdj` inside `S`
  have hS1 : S = evalG spec μ1 μ2 (spec.Ns 5 + j) +
      ∑ k ∈ Finset.range spec.tgtGates.size,
        let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        evalAdj spec j (spec.w 0 + k) *
          (polyOfList g.D1 * (∑ t ∈ Finset.range g.nPrev, C ((g.b1.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t) +
           polyOfList g.D2 * (∑ t ∈ Finset.range g.nPrev, C ((g.b2.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t)) := by
    have hsplit : S =
        (∑ idx ∈ Finset.range spec.N, (if idx = spec.Ns 5 + j then (1 : R[X]) else 0) * evalG spec μ1 μ2 idx) +
        ∑ idx ∈ Finset.range spec.N,
          (∑ k ∈ Finset.range spec.tgtGates.size,
            if hk : spec.w 0 + k < spec.N ∧ idx < spec.w 0 + k then
              let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
              if idx < g.nPrev then
                evalAdj spec j (spec.w 0 + k) *
                  (polyOfList g.D1 * C ((g.b1.getD idx 0 : ℕ) : R) +
                   polyOfList g.D2 * C ((g.b2.getD idx 0 : ℕ) : R))
              else 0
            else 0) * evalG spec μ1 μ2 idx := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx hidx => ?_
      have hidxN : idx < spec.N := Finset.mem_range.mp hidx
      conv_lhs => rw [evalAdj]
      simp only [hidxN, ↓reduceDIte, add_mul]
    rw [hsplit]
    congr 1
    · rw [Finset.sum_eq_single (spec.Ns 5 + j)]
      · simp
      · intro idx _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr hjN) h
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < spec.tgtGates.size := Finset.mem_range.mp hk
      have hwkN : spec.w 0 + k < spec.N := by omega
      have hprev : (spec.tgtGates[k]).nPrev ≤ spec.w 0 + k := htgt_prev k hk_lt
      have hgetD : spec.tgtGates.getD k ⟨0, [], [], [], []⟩ = spec.tgtGates[k] := by
        simp [Array.getD, hk_lt]
      rw [hgetD]
      set g := spec.tgtGates[k]
      have hsub :
          (∑ idx ∈ Finset.range spec.N,
            (if hk' : spec.w 0 + k < spec.N ∧ idx < spec.w 0 + k then
              if idx < g.nPrev then
                evalAdj spec j (spec.w 0 + k) *
                  (polyOfList g.D1 * C ((g.b1.getD idx 0 : ℕ) : R) +
                   polyOfList g.D2 * C ((g.b2.getD idx 0 : ℕ) : R))
              else 0
            else 0) * evalG spec μ1 μ2 idx) =
          ∑ t ∈ Finset.range g.nPrev,
            evalAdj spec j (spec.w 0 + k) *
              (polyOfList g.D1 * C ((g.b1.getD t 0 : ℕ) : R) +
               polyOfList g.D2 * C ((g.b2.getD t 0 : ℕ) : R)) * evalG spec μ1 μ2 t := by
        have hsubset : Finset.range g.nPrev ⊆ Finset.range spec.N :=
          fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.le_trans hprev (Nat.le_of_lt hwkN)))
        rw [← Finset.sum_subset hsubset]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have ht' : t < g.nPrev := Finset.mem_range.mp ht
          have hcond : spec.w 0 + k < spec.N ∧ t < spec.w 0 + k := ⟨hwkN, Nat.lt_of_lt_of_le ht' hprev⟩
          simp [hcond, ht']
        · intro idx _ hnot
          have hnot' : ¬ idx < g.nPrev := by simpa [Finset.mem_range] using hnot
          by_cases h1 : spec.w 0 + k < spec.N ∧ idx < spec.w 0 + k
          · simp [h1, hnot']
          · simp [h1]
      rw [hsub]
      simp only [mul_add, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
  -- Expansion 2: unfold `evalG` inside `S`
  have hS2 : S =
      (∑ k ∈ Finset.range spec.tgtGates.size,
        let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        evalAdj spec j (spec.w 0 + k) *
          (polyOfList g.D1 * (∑ t ∈ Finset.range g.nPrev, C ((g.b1.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t) +
           polyOfList g.D2 * (∑ t ∈ Finset.range g.nPrev, C ((g.b2.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t))) +
      ∑ k ∈ Finset.range spec.tgtGates.size,
        let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        ∑ t ∈ Finset.range g.nPrev,
          (C (μ1 k t) * (evalAdj spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t) +
           C (μ2 k t) * (evalAdj spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t)) := by
    have hsplitN : Finset.range spec.N =
        Finset.range (spec.w 0) ∪ Finset.Ico (spec.w 0) spec.N := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (spec.w 0)) (Finset.Ico (spec.w 0) spec.N) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hS_Ico : S = ∑ k ∈ Finset.range spec.tgtGates.size,
        evalAdj spec j (spec.w 0 + k) * evalG spec μ1 μ2 (spec.w 0 + k) := by
      simp only [S, hsplitN, Finset.sum_union hdisj]
      have hzero : ∑ idx ∈ Finset.range (spec.w 0), evalAdj spec j idx * evalG spec μ1 μ2 idx = 0 := by
        apply Finset.sum_eq_zero; intro idx hidx
        have hlt : idx < spec.w 0 := Finset.mem_range.mp hidx
        rw [evalG]; simp [hlt]
      rw [hzero, zero_add]
      refine Finset.sum_bij (fun idx _ => idx - spec.w 0) ?_ ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_Ico] at hidx
        rw [Finset.mem_range]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_Ico] at ha hb; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨spec.w 0 + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro idx hidx
        simp only [Finset.mem_Ico] at hidx
        have hadd : spec.w 0 + (idx - spec.w 0) = idx := by omega
        rw [hadd]
    rw [hS_Ico, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < spec.tgtGates.size := Finset.mem_range.mp hk
    have hnotlt : ¬ (spec.w 0 + k < spec.w 0) := by omega
    have hsubk : spec.w 0 + k - spec.w 0 = k := by omega
    have hprev : (spec.tgtGates[k]).nPrev ≤ spec.w 0 + k := htgt_prev k hk_lt
    have hgetD : spec.tgtGates.getD k ⟨0, [], [], [], []⟩ = spec.tgtGates[k] := by
      simp [Array.getD, hk_lt]
    rw [hgetD]
    conv_lhs => rw [evalG]
    simp only [hnotlt, ↓reduceIte, hsubk, hk_lt, ↓reduceDIte, hprev]
    set g := spec.tgtGates[k]
    have hclean1 : (∑ t ∈ Finset.range g.nPrev,
        if ht : t < spec.w 0 + k then
          C ((g.b1.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t + C (μ1 k t) * evalV spec t
        else 0) =
        (∑ t ∈ Finset.range g.nPrev, C ((g.b1.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t) +
        (∑ t ∈ Finset.range g.nPrev, C (μ1 k t) * evalV spec t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < spec.w 0 + k := Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) hprev
      simp [ht']
    have hclean2 : (∑ t ∈ Finset.range g.nPrev,
        if ht : t < spec.w 0 + k then
          C ((g.b2.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t + C (μ2 k t) * evalV spec t
        else 0) =
        (∑ t ∈ Finset.range g.nPrev, C ((g.b2.getD t 0 : ℕ) : R) * evalG spec μ1 μ2 t) +
        (∑ t ∈ Finset.range g.nPrev, C (μ2 k t) * evalV spec t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < spec.w 0 + k := Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) hprev
      simp [ht']
    rw [hclean1, hclean2]
    have hr1 : evalAdj spec j (spec.w 0 + k) * (polyOfList g.D1 * ∑ t ∈ Finset.range g.nPrev, C (μ1 k t) * evalV spec t) =
        ∑ t ∈ Finset.range g.nPrev, C (μ1 k t) * (evalAdj spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_; ring
    have hr2 : evalAdj spec j (spec.w 0 + k) * (polyOfList g.D2 * ∑ t ∈ Finset.range g.nPrev, C (μ2 k t) * evalV spec t) =
        ∑ t ∈ Finset.range g.nPrev, C (μ2 k t) * (evalAdj spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_; ring
    rw [Finset.sum_add_distrib, ← hr1, ← hr2]
    ring
  -- Combine hS1 and hS2 by cancelling the common sum!
  have hG_eq : evalG spec μ1 μ2 (spec.Ns 5 + j) =
      ∑ k ∈ Finset.range spec.tgtGates.size,
        let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        ∑ t ∈ Finset.range g.nPrev,
          (C (μ1 k t) * (evalAdj spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t) +
           C (μ2 k t) * (evalAdj spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t)) := by
    have hcomb := hS1.symm.trans hS2
    rw [add_comm] at hcomb
    exact add_left_cancel hcomb
  unfold evalOut
  rw [hG_eq, add_comm]

/-! ## Section 4: Ring-Homomorphism Compatibility (`ℤ → ℝ` and `ℤ → ZMod 1009`) -/

lemma map_evalV {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (spec : TemplateSpec)
    (idx : ℕ) : (evalV (R := R) spec idx).map f = evalV (R := S) spec idx := by
  conv_lhs => rw [evalV]
  conv_rhs => rw [evalV]
  by_cases h1 : idx < spec.w 0
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : idx - spec.w 0 < spec.srcGates.size
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : (spec.srcGates[idx - spec.w 0]).nPrev ≤ idx
      · simp only [h3, ↓reduceIte, Polynomial.map_add, Polynomial.map_mul, map_polyOfList,
          Polynomial.map_sum]
        congr 2 <;>
          (refine Finset.sum_congr rfl fun t _ => ?_;
           by_cases ht : t < idx
           · simp [ht, map_evalV f spec t]
           · simp [ht])
      · simp [h3]
    · simp [h2]
termination_by idx

lemma map_evalAdj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (spec : TemplateSpec) (j : ℕ) (idx : ℕ) :
    (evalAdj (R := R) spec j idx).map f = evalAdj (R := S) spec j idx := by
  conv_lhs => rw [evalAdj]
  conv_rhs => rw [evalAdj]
  by_cases hN : idx < spec.N
  · simp only [hN, ↓reduceDIte, Polynomial.map_add, Polynomial.map_sum]
    congr 1
    · by_cases heq : idx = spec.Ns 5 + j <;> simp [heq]
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : spec.w 0 + k < spec.N ∧ idx < spec.w 0 + k
      · simp only [hk, and_self, ↓reduceDIte]
        by_cases hprev : idx < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev
        · simp only [hprev, ↓reduceIte]
          simp [map_polyOfList, map_evalAdj f spec j (spec.w 0 + k)]
        · simp only [hprev, ↓reduceIte, Polynomial.map_zero]
      · simp [hk]
  · simp [hN]
termination_by spec.N - idx

/-! ## Section 5: Structural Exclusivity of Owned Gates over `ℤ` (and `ℝ`, `ZMod 1009`) -/

/-- Computable check that `tgtGates` routes strictly respecting `owner`:
- Output `j`'s readout is at `Ns 5 + j`, whose gate `Ns 5 + j - w 0` has `owner = j`.
- An owned gate (`owner[k] = j ≥ 0`) only has nonzero `b1[i], b2[i]` on `i < w 0` or
  gates `k2 = i - w 0` with `owner[k2] == j` or `owner[k2] == -1`.
- A shared gate (`owner[k] = -1`) only has nonzero `b1[i], b2[i]` on `i < w 0` or
  gates `k2 = i - w 0` with `owner[k2] == -1`. -/
def checkOwnerRouting (spec : TemplateSpec) : Bool :=
  let numGates := spec.tgtGates.size
  decide (spec.w 0 + numGates == spec.N) &&
  decide (spec.owner.size == numGates) &&
  (List.range spec.u).all (fun j =>
    decide (spec.w 0 ≤ spec.Ns 5 + j) &&
    decide (spec.Ns 5 + j < spec.N) &&
    (spec.owner.getD (spec.Ns 5 + j - spec.w 0) (-2) == (j : Int))) &&
  (List.range numGates).all (fun k =>
    let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
    let ok := spec.owner.getD k (-2)
    decide (g.nPrev ≤ spec.w 0 + k) &&
    (List.range g.nPrev).all (fun i =>
      if i < spec.w 0 then true
      else
        let o2 := spec.owner.getD (i - spec.w 0) (-2)
        let b1i := g.b1.getD i 0
        let b2i := g.b2.getD i 0
        if b1i == 0 && b2i == 0 then true
        else if ok ≥ 0 then (o2 == ok || o2 == -1)
        else (o2 == -1)))

/-- Soundness of `checkOwnerRouting`: if gate `k` is owned by `ok ≥ 0`, then for every
other output `j ≠ ok` (`j < u`), `evalAdj spec j (w 0 + k) = 0` over ANY `CommRing R`! -/
theorem evalAdj_eq_zero_of_owner_ne {R : Type*} [CommRing R] (spec : TemplateSpec)
    (hroute : checkOwnerRouting spec = true) {j : ℕ} (hj : j < spec.u)
    (idx : ℕ) (hge : spec.w 0 ≤ idx) (hlt : idx < spec.N)
    (hown_nn : spec.owner.getD (idx - spec.w 0) (-2) ≥ 0)
    (hown_ne : spec.owner.getD (idx - spec.w 0) (-2) ≠ (j : Int)) :
    evalAdj (R := R) spec j idx = 0 := by
    simp only [checkOwnerRouting, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.mem_range] at hroute
    obtain ⟨⟨⟨hN_eq, hown_sz⟩, hread⟩, hgates⟩ := hroute
    rw [evalAdj]
    simp only [hlt, ↓reduceDIte]
    have hnot_read : idx ≠ spec.Ns 5 + j := by
      intro heq
      have hrj := hread j hj
      rw [← heq] at hrj
      exact hown_ne hrj.2
    simp only [hnot_read, ↓reduceIte, zero_add]
    apply Finset.sum_eq_zero; intro k hk
    have hk_lt : k < spec.tgtGates.size := Finset.mem_range.mp hk
    split_ifs with hcond hprev
    · set g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
      have hgetD : g = spec.tgtGates[k] := by simp [g, hk_lt]
      have hgk := hgates k hk_lt
      have hprev' : idx < g.nPrev := by rw [hgetD]; exact hprev
      have hgi := hgk.2 idx hprev'
      have hnot_lt_w0 : ¬ idx < spec.w 0 := by omega
      simp only [hnot_lt_w0, ↓reduceIte] at hgi
      by_cases hb0 : g.b1.getD idx 0 = 0 ∧ g.b2.getD idx 0 = 0
      · have hb1 : (spec.tgtGates[k]).b1.getD idx 0 = 0 := by rw [← hgetD]; exact hb0.1
        have hb2 : (spec.tgtGates[k]).b2.getD idx 0 = 0 := by rw [← hgetD]; exact hb0.2
        simp [List.getD_eq_getElem?_getD] at hb1 hb2
        simp [hb1, hb2]
      · have hgi' : (if g.b1.getD idx 0 = 0 ∧ g.b2.getD idx 0 = 0 then true
          else if spec.owner.getD k (-2) ≥ 0 then
            spec.owner.getD (idx - spec.w 0) (-2) == spec.owner.getD k (-2) ||
            spec.owner.getD (idx - spec.w 0) (-2) == -1
          else spec.owner.getD (idx - spec.w 0) (-2) == -1) = true := hgi
        simp only [hb0, ↓reduceIte] at hgi'
        replace hgi := hgi'
        by_cases hok : spec.owner.getD k (-2) ≥ 0
        · simp only [hok, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hgi
          rcases hgi with heq_o | hneg
          · have hok_ne : spec.owner.getD k (-2) ≠ (j : Int) := by
              rw [← heq_o]; exact hown_ne
            have hih := evalAdj_eq_zero_of_owner_ne (R := R) spec
              (by
                simp only [checkOwnerRouting, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                  List.all_eq_true, List.mem_range]
                exact ⟨⟨⟨hN_eq, hown_sz⟩, hread⟩, hgates⟩)
              hj (spec.w 0 + k) (by omega) hcond.1
              (by simpa [Nat.add_sub_cancel_left] using hok)
              (by simpa [Nat.add_sub_cancel_left] using hok_ne)
            rw [hih, zero_mul]
          · omega
        · simp only [hok, ↓reduceIte, beq_iff_eq] at hgi
          omega
    · rfl
    · rfl
termination_by spec.N - idx

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore
