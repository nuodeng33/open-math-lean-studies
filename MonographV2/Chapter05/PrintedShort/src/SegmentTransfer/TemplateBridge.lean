import SegmentTransfer.TemplateVerify

/-!
# Master Soundness Bridge: From `verifyTemplateAll` (`rfl`) to `TemplateCert i` over `ℝ`

Completes the exact soundness link from base-`2^32` Kronecker verification over `ZMod 1009`
to real-polynomial invertibility (`V_det_ne_zero` and `J_surj` in `TemplateCert i`):
1. Proves `coeff_evalAdjPack` (exact agreement of `evalAdjPack` with `evalAdj` mod 1009).
2. Defines `RowDesc`, `ownedRowDescs`, `sharedRowDescs`, and proves `rowPolyPack` matches
   `rowPoly` over `ZMod 1009` on all columns `< hj`.
3. Proves `lane_dropSchurCols`, `lane_takeSchurCols`, and the `Fin K ↔ Σ j, Fin (rem j)`
   offset decoding.
4. Defines `TemplateWitnessData` and `verifyTemplateAll`, and constructs `templateCert_of_verify`:
   a single `rfl` check of `verifyTemplateAll i spec wit = true` yields `TemplateCert i`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateBridge

open Polynomial Matrix
open MultiplicationBudget.BudgetAsymptotics
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.Kronecker
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.KronMat
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateVerify

/-! ## Section 1: Soundness of `evalAdjPack` -/

lemma lanesLt_evalAdjPackStep (spec : TemplateSpec) (M j idx : ℕ) (adjArr : Array ℕ) :
    ∀ k acc, lanesLt acc M = true → lanesLt (evalAdjPackStep spec M j idx adjArr k acc) M = true
  | 0, acc, hacc => hacc
  | k + 1, acc, hacc => by
      simp only [evalAdjPackStep]
      have hih := lanesLt_evalAdjPackStep spec M j idx adjArr k acc hacc
      split_ifs <;> first | exact hih | exact lanesLt_polyMod M _

lemma size_set_bang {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!]

lemma getD_set_bang {α : Type*} (a : Array α) (i t : ℕ) (v d : α) (hi : i < a.size) :
    (a.set! i v).getD t d = if t = i then v else a.getD t d := by
  by_cases hti : t = i
  · subst hti
    simp [Array.getD, Array.set!, hi]
  · by_cases ht : t < a.size
    · simp [Array.getD, Array.set!, ht, hti, Ne.symm hti]
    · simp [Array.getD, Array.set!, ht, hti]

lemma set_bang_eq_of_not_lt {α : Type*} (a : Array α) (i : ℕ) (v : α) (h : ¬ i < a.size) :
    a.set! i v = a := by
  simp [Array.set!, Array.setIfInBounds, h]

lemma size_evalAdjPackLoop (spec : TemplateSpec) (M j : ℕ) :
    ∀ rem arr, (evalAdjPackLoop spec M j rem arr).size = arr.size
  | 0, _ => rfl
  | rem + 1, arr => by
      simp only [evalAdjPackLoop]
      rw [size_evalAdjPackLoop, size_set_bang]

lemma getD_evalAdjPackLoop_ge (spec : TemplateSpec) (M j : ℕ) :
    ∀ rem arr t, rem ≤ t → (evalAdjPackLoop spec M j rem arr).getD t 0 = arr.getD t 0
  | 0, _, _, _ => rfl
  | rem + 1, arr, t, ht => by
      simp only [evalAdjPackLoop]
      rw [getD_evalAdjPackLoop_ge spec M j rem _ t (by omega)]
      by_cases hsz : rem < arr.size
      · rw [getD_set_bang arr rem t _ 0 hsz]
        simp [show t ≠ rem by omega]
      · rw [set_bang_eq_of_not_lt arr rem _ hsz]

lemma lanesLt_evalAdjPackLoop (spec : TemplateSpec) (M j : ℕ) :
    ∀ rem arr, (∀ t, lanesLt (arr.getD t 0) M = true) →
      ∀ t, lanesLt ((evalAdjPackLoop spec M j rem arr).getD t 0) M = true
  | 0, arr, harr, t => harr t
  | rem + 1, arr, harr, t => by
      simp only [evalAdjPackLoop]
      apply lanesLt_evalAdjPackLoop spec M j rem _ _ t
      intro s
      by_cases hsz : rem < arr.size
      · rw [getD_set_bang arr rem s _ 0 hsz]
        by_cases hsr : s = rem
        · simp only [hsr, ↓reduceIte]
          apply lanesLt_evalAdjPackStep
          split_ifs
          · exact lanesLt_polyMod M _
          · exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)
        · simp only [hsr, ↓reduceIte]; exact harr s
      · rw [set_bang_eq_of_not_lt arr rem _ hsz]; exact harr s

lemma lanesLt_evalAdjPack (spec : TemplateSpec) (M j t : ℕ) :
    lanesLt ((evalAdjPack spec M j).getD t 0) M = true := by
  apply lanesLt_evalAdjPackLoop
  intro s
  have h0 : (Array.replicate spec.N 0).getD s 0 = 0 := by simp [Array.getD]
  rw [h0]
  exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)

lemma coeff_evalAdjPackStep {spec : TemplateSpec} {M j idx : ℕ} (hM : M ≤ 256)
    (adjArr : Array ℕ) (hadj_lt : ∀ t, lanesLt (adjArr.getD t 0) M = true)
    (hadj_eq : ∀ r, idx < r → r < spec.N → ∀ k < M,
      ((lane (adjArr.getD r 0) k : ℕ) : ZMod 1009) = (evalAdj (R := ZMod 1009) spec j r).coeff k) :
    ∀ m acc, lanesLt acc M = true → ∀ k < M,
      ((lane (evalAdjPackStep spec M j idx adjArr m acc) k : ℕ) : ZMod 1009) =
        (polyOfPack M acc +
          ∑ r ∈ Finset.range m,
            if spec.w 0 + r < spec.N ∧ idx < spec.w 0 + r then
              let g := spec.tgtGates.getD r ⟨0, [], [], [], []⟩
              if idx < g.nPrev then
                evalAdj (R := ZMod 1009) spec j (spec.w 0 + r) *
                  (polyOfList g.D1 * C ((g.b1.getD idx 0 : ℕ) : ZMod 1009) +
                   polyOfList g.D2 * C ((g.b2.getD idx 0 : ℕ) : ZMod 1009))
              else 0
            else 0).coeff k
  | 0, acc, _, k, hk => by
      simp [evalAdjPackStep, coeff_polyOfPack, hk]
  | m + 1, acc, hacc, k, hk => by
      simp only [evalAdjPackStep]
      have hih_lt := lanesLt_evalAdjPackStep spec M j idx adjArr m acc hacc
      have hih := coeff_evalAdjPackStep hM adjArr hadj_lt hadj_eq m acc hacc k hk
      rw [Finset.sum_range_succ, ← add_assoc, coeff_add, ← hih]
      by_cases hcond : spec.w 0 + m < spec.N ∧ idx < spec.w 0 + m
      · simp only [hcond, and_self, ↓reduceIte]
        set g := spec.tgtGates.getD m ⟨0, [], [], [], []⟩
        by_cases hprev : idx < g.nPrev
        · simp only [hprev, ↓reduceIte]
          by_cases hb0 : g.b1.getD idx 0 % 1009 = 0 ∧ g.b2.getD idx 0 % 1009 = 0
          · have hbeq : (g.b1.getD idx 0 % 1009 == 0 && g.b2.getD idx 0 % 1009 == 0) = true := by
              rw [hb0.1, hb0.2]; rfl
            simp only [hbeq, ↓reduceIte]
            have h1 : ((g.b1.getD idx 0 : ℕ) : ZMod 1009) = 0 := by rw [← ZMod.natCast_mod, hb0.1]; simp
            have h2 : ((g.b2.getD idx 0 : ℕ) : ZMod 1009) = 0 := by rw [← ZMod.natCast_mod, hb0.2]; simp
            rw [h1, h2]; simp
          · have hbeq : (g.b1.getD idx 0 % 1009 == 0 && g.b2.getD idx 0 % 1009 == 0) = false := by
              rw [Bool.eq_false_iff]; intro h
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact hb0 h
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            set ak := adjArr.getD (spec.w 0 + m) 0 with hak_def
            by_cases hak0 : ak = 0
            · have hbeq2 : (ak == 0) = true := beq_iff_eq.mpr hak0
              simp only [hbeq2, ↓reduceIte]
              have hzero : ∀ r < M, (evalAdj (R := ZMod 1009) spec j (spec.w 0 + m)).coeff r = 0 := by
                intro r hr
                rw [← hadj_eq (spec.w 0 + m) hcond.2 hcond.1 r hr, ← hak_def, hak0, lane_zero]; simp
              have hmul0 : (evalAdj (R := ZMod 1009) spec j (spec.w 0 + m) *
                  (polyOfList g.D1 * C ((g.b1.getD idx 0 : ℕ) : ZMod 1009) +
                   polyOfList g.D2 * C ((g.b2.getD idx 0 : ℕ) : ZMod 1009))).coeff k = 0 := by
                have := coeff_mul_truncate (M := M) (P := evalAdj (R := ZMod 1009) spec j (spec.w 0 + m))
                  (P' := 0) (Q := polyOfList g.D1 * C ((g.b1.getD idx 0 : ℕ) : ZMod 1009) +
                   polyOfList g.D2 * C ((g.b2.getD idx 0 : ℕ) : ZMod 1009))
                  (Q' := polyOfList g.D1 * C ((g.b1.getD idx 0 : ℕ) : ZMod 1009) +
                   polyOfList g.D2 * C ((g.b2.getD idx 0 : ℕ) : ZMod 1009))
                  (fun r hr => by simp [hzero r hr]) (fun _ _ => rfl) hk
                simpa using this
              rw [hmul0, add_zero]
            · have hbeq2 : (ak == 0) = false := Bool.eq_false_iff.mpr (by simpa using hak0)
              simp only [hbeq2, Bool.false_eq_true, ↓reduceIte]
              set t1 := if g.b1.getD idx 0 % 1009 == 0 then 0
                else polyScaleMod M (g.b1.getD idx 0 % 1009) (polyMod M (polyPack g.D1))
              set t2 := if g.b2.getD idx 0 % 1009 == 0 then 0
                else polyScaleMod M (g.b2.getD idx 0 % 1009) (polyMod M (polyPack g.D2))
              have ht1_lt : lanesLt t1 M = true := by
                dsimp only [t1]; split_ifs
                · exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)
                · exact lanesLt_polyMod M _
              have ht2_lt : lanesLt t2 M = true := by
                dsimp only [t2]; split_ifs
                · exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)
                · exact lanesLt_polyMod M _
              have hsumD_lt : lanesLt (polyAddMod M t1 t2) M = true := lanesLt_polyMod M _
              have hmul_lt : lanesLt (polyMulMod M ak (polyAddMod M t1 t2)) M = true :=
                lanesLt_polyMod M _
              rw [coeff_polyAddMod hih_lt hmul_lt k hk, coeff_add, coeff_polyOfPack, coeff_polyOfPack]
              simp only [hk, ↓reduceIte]
              congr 1
              rw [coeff_polyMulMod hM (hadj_lt (spec.w 0 + m)) hsumD_lt k hk]
              apply coeff_mul_truncate _ _ hk
              · intro r hr
                rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]
                exact hadj_eq (spec.w 0 + m) hcond.2 hcond.1 r hr
              · intro r hr
                rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]
                rw [coeff_polyAddMod ht1_lt ht2_lt r hr, coeff_add, coeff_add]
                congr 1
                · rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]
                  dsimp only [t1]
                  by_cases hb1z : g.b1.getD idx 0 % 1009 = 0
                  · simp only [beq_iff_eq.mpr hb1z, ↓reduceIte, lane_zero, Nat.cast_zero]
                    have h1 : ((g.b1.getD idx 0 : ℕ) : ZMod 1009) = 0 := by
                      rw [← ZMod.natCast_mod, hb1z]; simp
                    rw [h1]; simp
                  · have hne1 : (g.b1.getD idx 0 % 1009 == 0) = false :=
                      Bool.eq_false_iff.mpr (by simpa using hb1z)
                    simp only [hne1, Bool.false_eq_true, ↓reduceIte]
                    rw [coeff_polyScaleMod (lanesLt_polyMod M _) r hr, ZMod.natCast_mod,
                        coeff_C_mul, coeff_mul_C, mul_comm, coeff_polyOfPack]
                    simp only [hr, ↓reduceIte, lane_polyMod, lane_polyPack, coeff_polyOfList]
                    congr 1
                    by_cases hrl : r < g.D1.length
                    · simp [hrl, List.getD_eq_getElem?_getD, ZMod.natCast_mod]
                    · simp [hrl]
                · rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]
                  dsimp only [t2]
                  by_cases hb2z : g.b2.getD idx 0 % 1009 = 0
                  · simp only [beq_iff_eq.mpr hb2z, ↓reduceIte, lane_zero, Nat.cast_zero]
                    have h2 : ((g.b2.getD idx 0 : ℕ) : ZMod 1009) = 0 := by
                      rw [← ZMod.natCast_mod, hb2z]; simp
                    rw [h2]; simp
                  · have hne2 : (g.b2.getD idx 0 % 1009 == 0) = false :=
                      Bool.eq_false_iff.mpr (by simpa using hb2z)
                    simp only [hne2, Bool.false_eq_true, ↓reduceIte]
                    rw [coeff_polyScaleMod (lanesLt_polyMod M _) r hr, ZMod.natCast_mod,
                        coeff_C_mul, coeff_mul_C, mul_comm, coeff_polyOfPack]
                    simp only [hr, ↓reduceIte, lane_polyMod, lane_polyPack, coeff_polyOfList]
                    congr 1
                    by_cases hrl : r < g.D2.length
                    · simp [hrl, List.getD_eq_getElem?_getD, ZMod.natCast_mod]
                    · simp [hrl]
        · simp [hprev]
      · simp [hcond]

lemma coeff_evalAdjPackLoop {spec : TemplateSpec} {M j : ℕ} (hM : M ≤ 256) :
    ∀ rem arr, arr.size = spec.N → rem ≤ spec.N →
      (∀ t, lanesLt (arr.getD t 0) M = true) →
      (∀ r, rem ≤ r → r < spec.N → ∀ k < M,
        ((lane (arr.getD r 0) k : ℕ) : ZMod 1009) = (evalAdj (R := ZMod 1009) spec j r).coeff k) →
      ∀ r < spec.N, ∀ k < M,
        ((lane ((evalAdjPackLoop spec M j rem arr).getD r 0) k : ℕ) : ZMod 1009) =
          (evalAdj (R := ZMod 1009) spec j r).coeff k
  | 0, arr, _, _, _, heq, r, hr, k, hk => heq r (Nat.zero_le r) hr k hk
  | rem + 1, arr, hsz, hle, hlt, heq, r, hr, k, hk => by
      simp only [evalAdjPackLoop]
      apply coeff_evalAdjPackLoop hM rem _ (by rw [size_set_bang, hsz]) (by omega)
      · intro t
        rw [getD_set_bang arr rem t _ 0 (by omega)]
        by_cases htr : t = rem
        · simp only [htr, ↓reduceIte]
          apply lanesLt_evalAdjPackStep
          split_ifs
          · exact lanesLt_polyMod M _
          · exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)
        · simp only [htr, ↓reduceIte]; exact hlt t
      · intro s hs1 hs2 c hc
        rw [getD_set_bang arr rem s _ 0 (by omega)]
        by_cases hsr : s = rem
        · subst hsr
          simp only [↓reduceIte]
          have hinit_lt : lanesLt (if s == spec.Ns 5 + j then polyMod M 1 else 0) M = true := by
            split_ifs
            · exact lanesLt_polyMod M _
            · exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)
          rw [coeff_evalAdjPackStep hM arr hlt (fun r' hr'1 hr'2 => heq r' (by omega) hr'2)
                spec.tgtGates.size _ hinit_lt c hc]
          conv_rhs => rw [evalAdj]
          simp only [hs2, ↓reduceDIte, coeff_add]
          congr 1
          · rw [coeff_polyOfPack]; simp only [hc, ↓reduceIte]
            by_cases hread : s = spec.Ns 5 + j
            · simp only [hread, beq_self_eq_true, ↓reduceIte, lane_polyMod, hc]
              have h1 : lane 1 c = if c = 0 then 1 else 0 := by
                have := lane_one_shiftLeft_32 0 c
                simpa using this
              rw [h1, coeff_one]
              by_cases hc0 : c = 0
              · subst hc0; simp
              · simp [hc0]
            · have hne : (s == spec.Ns 5 + j) = false := Bool.eq_false_iff.mpr (by simpa using hread)
              simp [hne, hread, lane_zero]
        · simp only [hsr, ↓reduceIte]
          exact heq s (by omega) hs2 c hc
      · exact hr
      · exact hk

/-- Master soundness of `evalAdjPack`: for `M ≤ 256`, every `idx < spec.N`, and `k < M`,
lane `k` of `(evalAdjPack spec M j).getD idx 0` equals `(evalAdj spec j idx).coeff k` in `ZMod 1009`. -/
theorem coeff_evalAdjPack {spec : TemplateSpec} {M j : ℕ} (hM : M ≤ 256)
    (idx : ℕ) (hidx : idx < spec.N) (k : ℕ) (hk : k < M) :
    ((lane ((evalAdjPack spec M j).getD idx 0) k : ℕ) : ZMod 1009) =
      (evalAdj (R := ZMod 1009) spec j idx).coeff k := by
  apply coeff_evalAdjPackLoop hM spec.N (Array.replicate spec.N 0) (by simp) le_rfl
  · intro t
    have h0 : (Array.replicate spec.N 0).getD t 0 = 0 := by simp [Array.getD]
    rw [h0]
    exact lanesLt_mono (m := 0) (by rfl) (Nat.zero_le M)
  · intro r hr1 hr2; omega
  · exact hidx
  · exact hk

/-! ## Section 2: Row Descriptors, `rowPoly`, and `rowPolyPack` -/

/-- Each row of the `L × L` Jacobian corresponds to one scalar parameter:
either readout `lam j₀ r` or gate-side parameter `μ1 k t` (`side = false`) / `μ2 k t` (`side = true`). -/
inductive RowDesc where
  | readout (j₀ r : ℕ)
  | gateSide (k : ℕ) (side : Bool) (t : ℕ)
  deriving Repr, DecidableEq

/-- Exact response polynomial on output `j` for parameter `rd` over any `CommRing R`. -/
noncomputable def rowPoly {R : Type*} [CommRing R] (spec : TemplateSpec) (j : ℕ) : RowDesc → R[X]
  | .readout j₀ r => if j = j₀ then evalV spec r else 0
  | .gateSide k side t =>
      let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
      evalAdj spec j (spec.w 0 + k) * polyOfList (if side then g.D2 else g.D1) * evalV spec t

lemma map_rowPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (spec : TemplateSpec) (j : ℕ) (rd : RowDesc) :
    (rowPoly (R := R) spec j rd).map f = rowPoly (R := S) spec j rd := by
  cases rd with
  | readout j₀ r =>
    dsimp only [rowPoly]
    split_ifs
    · exact map_evalV f spec r
    · simp
  | gateSide k side t =>
    dsimp only [rowPoly]
    simp only [Polynomial.map_mul, map_evalAdj, map_polyOfList, map_evalV]

/-- Packed `ZMod 1009` response polynomial on output `j`, truncated to `< hj` lanes. -/
def rowPolyPack (spec : TemplateSpec) (M : ℕ) (vArr : Array ℕ) (adjArrs : Array (Array ℕ))
    (j hj : ℕ) : RowDesc → ℕ
  | .readout j₀ r => if j == j₀ then polyMod hj (vArr.getD r 0) else 0
  | .gateSide k side t =>
      let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
      let aj := (adjArrs.getD j #[]).getD (spec.w 0 + k) 0
      let dP := polyMod M (polyPack (if side then g.D2 else g.D1))
      let mult := polyMulMod hj aj dP
      polyMulMod hj (vArr.getD t 0) mult

/-- Check that `rd` references valid parameter indices inside `spec`. -/
def rowDescInBounds (spec : TemplateSpec) : RowDesc → Bool
  | .readout _ r => decide (r < spec.N)
  | .gateSide k _ t =>
      decide (k < spec.tgtGates.size) &&
      decide (t < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev)

/-- Check that `rd` is exclusively owned by output `j₁`. -/
def rowDescOwnedBy (spec : TemplateSpec) (j₁ : ℕ) : RowDesc → Bool
  | .readout j₀ _ => decide (j₀ = j₁)
  | .gateSide k _ _ => spec.owner.getD k (-2) == (j₁ : Int)

lemma rowPoly_eq_zero_of_ownedBy_ne {R : Type*} [CommRing R] {spec : TemplateSpec}
    (hwf : specWellFormed spec) (hroute : checkOwnerRouting spec = true)
    {j₁ j₂ : ℕ} (hj₂ : j₂ < spec.u) (hne : j₂ ≠ j₁)
    {rd : RowDesc} (hin : rowDescInBounds spec rd = true)
    (hown : rowDescOwnedBy spec j₁ rd = true) :
    rowPoly (R := R) spec j₂ rd = 0 := by
  have ⟨hN_eq, htgt_eq, _, _, _⟩ := hwf
  cases rd with
  | readout j₀ r =>
    simp only [rowDescOwnedBy, decide_eq_true_eq] at hown
    subst hown
    simp [rowPoly, hne]
  | gateSide k side t =>
    simp only [rowDescInBounds, Bool.and_eq_true, decide_eq_true_eq] at hin
    simp only [rowDescOwnedBy, beq_iff_eq] at hown
    dsimp only [rowPoly]
    have hadj : evalAdj (R := R) spec j₂ (spec.w 0 + k) = 0 := by
      apply evalAdj_eq_zero_of_owner_ne spec hroute hj₂ (spec.w 0 + k) (by omega) (by omega)
      · rw [Nat.add_sub_cancel_left, hown]; exact Int.natCast_nonneg j₁
      · rw [Nat.add_sub_cancel_left, hown]; exact fun h => hne (Int.ofNat.inj h).symm
    rw [hadj, zero_mul, zero_mul]

/-- Soundness of `rowPolyPack`: for `j < spec.u` and `hj ≤ M ≤ 256`, every column `c < hj` of
`rowPolyPack` equals `(rowPoly (R := ZMod 1009) spec j rd).coeff c`. -/
theorem coeff_rowPolyPack {spec : TemplateSpec} {M j hj : ℕ}
    (hM : M ≤ 256) (hhj : hj ≤ M) (hj_lt : j < spec.u) (hwf : specWellFormed spec)
    (rd : RowDesc) (hin : rowDescInBounds spec rd = true) (c : ℕ) (hc : c < hj) :
    ((lane (rowPolyPack spec M (evalVPack spec M)
        (((List.range spec.u).map fun j' => evalAdjPack spec M j').toArray) j hj rd) c : ℕ) : ZMod 1009) =
      (rowPoly (R := ZMod 1009) spec j rd).coeff c := by
  have ⟨hN_eq, htgt_eq, _, htgt_prev, _⟩ := hwf
  cases rd with
  | readout j₀ r =>
    simp only [rowDescInBounds, decide_eq_true_eq] at hin
    dsimp only [rowPolyPack, rowPoly]
    by_cases hjj : j = j₀
    · simp only [hjj, beq_self_eq_true, ↓reduceIte]
      rw [lane_polyMod]; simp only [hc, ↓reduceIte, ZMod.natCast_mod]
      exact coeff_evalVPack hM hwf r hin c (lt_of_lt_of_le hc hhj)
    · have hne : (j == j₀) = false := Bool.eq_false_iff.mpr (by simpa using hjj)
      simp [hne, hjj, lane_zero]
  | gateSide k side t =>
    simp only [rowDescInBounds, Bool.and_eq_true, decide_eq_true_eq] at hin
    have hk_lt : k < spec.tgtGates.size := hin.1
    have hgetD : spec.tgtGates.getD k ⟨0, [], [], [], []⟩ = spec.tgtGates[k] := by
      simp [Array.getD, hk_lt]
    have ht_lt : t < spec.N := by
      have h1 := hin.2
      rw [hgetD] at h1
      have h2 := htgt_prev k hk_lt
      omega
    have hwk_lt : spec.w 0 + k < spec.N := by omega
    dsimp only [rowPolyPack, rowPoly]
    set g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
    set vArr := evalVPack spec M
    set adjArrs := ((List.range spec.u).map fun j' => evalAdjPack spec M j').toArray
    have hgetAdj : adjArrs.getD j #[] = evalAdjPack spec M j := by
      simp [adjArrs, Array.getD, hj_lt]
    have hV_lt : lanesLt (vArr.getD t 0) M = true := lanesLt_evalVPackLoop spec M spec.N t
    have hD_lt : lanesLt (polyMod M (polyPack (if side then g.D2 else g.D1))) M = true :=
      lanesLt_polyMod M _
    have hA_lt : lanesLt ((adjArrs.getD j #[]).getD (spec.w 0 + k) 0) M = true := by
      rw [hgetAdj]; exact lanesLt_evalAdjPack spec M j (spec.w 0 + k)
    have hmult_lt : lanesLt (polyMulMod hj ((adjArrs.getD j #[]).getD (spec.w 0 + k) 0)
        (polyMod M (polyPack (if side then g.D2 else g.D1)))) hj = true :=
      lanesLt_polyMod hj _
    rw [coeff_polyMulMod hM hV_lt hmult_lt c hc]
    rw [mul_comm (evalAdj (R := ZMod 1009) spec j (spec.w 0 + k) *
        polyOfList (if side then g.D2 else g.D1)) (evalV spec t)]
    apply coeff_mul_truncate (M := hj) _ _ hc
    · intro r hr
      rw [coeff_polyOfPack]; simp only [lt_of_lt_of_le hr hhj, ↓reduceIte]
      exact coeff_evalVPack hM hwf t ht_lt r (lt_of_lt_of_le hr hhj)
    · intro r hr
      rw [coeff_polyOfPack]; simp only [hr, ↓reduceIte]
      rw [coeff_polyMulMod hM hA_lt hD_lt r hr]
      apply coeff_mul_truncate (M := hj) _ _ hr
      · intro s hs
        rw [coeff_polyOfPack]; simp only [lt_of_lt_of_le hs hhj, ↓reduceIte, hgetAdj]
        exact coeff_evalAdjPack hM (spec.w 0 + k) hwk_lt s (lt_of_lt_of_le hs hhj)
      · intro s hs
        rw [coeff_polyOfPack]; simp only [lt_of_lt_of_le hs hhj, ↓reduceIte]
        rw [lane_polyMod]; simp only [lt_of_lt_of_le hs hhj, ↓reduceIte, lane_polyPack, coeff_polyOfList]
        by_cases hsl : s < (if side then g.D2 else g.D1).length
        · simp [hsl, List.getD_eq_getElem?_getD, ZMod.natCast_mod]
        · simp [hsl]

/-! ## Section 3: Column Partition (`dropSchurCols` / `takeSchurCols`) & Offset Decoding -/

lemma lane_dropSchurCols (N rj x c : ℕ) :
    lane (dropSchurCols N rj x) c = lane x (if c < N then c else c + rj) := by
  unfold dropSchurCols
  dsimp only
  rw [lane_eq_div_mod, lane_eq_div_mod]
  have hshl : (x >>> (32 * (N + rj))) <<< (32 * N) = (x / B32 ^ (N + rj)) * B32 ^ N := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, B32_eq, ← pow_mul, ← pow_mul]
  rw [hshl]
  by_cases hc : c < N
  · simp only [hc, ↓reduceIte]
    have hpow : B32 ^ N = B32 ^ c * B32 ^ (N - c) := by rw [← pow_add]; congr 1; omega
    have h1 : (x % B32 ^ N + x / B32 ^ (N + rj) * B32 ^ N) / B32 ^ c =
        (x % B32 ^ N) / B32 ^ c + x / B32 ^ (N + rj) * B32 ^ (N - c) := by
      rw [hpow, ← mul_assoc, mul_comm (x / B32 ^ (N + rj)) (B32 ^ c), mul_assoc,
          Nat.add_mul_div_left _ _ (pow_pos B32_pos c)]
    rw [h1]
    have hmulB : B32 ^ (N - c) = B32 * B32 ^ (N - c - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hmulB, ← mul_assoc, mul_comm (x / B32 ^ (N + rj)) B32, mul_assoc,
        Nat.add_mul_mod_self_left]
    have hdiv_mod : (x % B32 ^ N) / B32 ^ c = (x / B32 ^ c) % B32 ^ (N - c) := by
      have hdecomp : x = x % B32 ^ N + (x / B32 ^ N) * (B32 ^ c * B32 ^ (N - c)) := by
        rw [← hpow, mul_comm]; exact (Nat.mod_add_div x (B32 ^ N)).symm
      have hxdiv : x / B32 ^ c = (x % B32 ^ N) / B32 ^ c + (x / B32 ^ N) * B32 ^ (N - c) := by
        conv_lhs => rw [hdecomp]
        rw [mul_left_comm (x / B32 ^ N) (B32 ^ c) (B32 ^ (N - c)),
            Nat.add_mul_div_left _ _ (pow_pos B32_pos c)]
      rw [hxdiv, Nat.add_mul_mod_self_right]; symm; rw [Nat.mod_eq_of_lt]
      exact (Nat.div_lt_iff_lt_mul (pow_pos B32_pos c)).mpr
        (by rw [mul_comm, ← hpow]; exact Nat.mod_lt x (pow_pos B32_pos N))
    rw [hdiv_mod, hmulB, Nat.mod_mul_right_mod]
  · simp only [hc, ↓reduceIte]
    have hpow : B32 ^ c = B32 ^ N * B32 ^ (c - N) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (pow_pos B32_pos N),
        Nat.div_eq_of_lt (Nat.mod_lt x (pow_pos B32_pos N)), zero_add,
        Nat.div_div_eq_div_mul, ← pow_add]
    have hexp : N + rj + (c - N) = c + rj := by omega
    rw [hexp]

lemma lane_takeSchurCols (N rj x c : ℕ) (hc : c < rj) :
    lane (takeSchurCols N rj x) c = lane x (N + c) := by
  unfold takeSchurCols
  rw [lane_eq_div_mod, lane_eq_div_mod]
  have hsh : x >>> (32 * N) = x / B32 ^ N := by
    rw [Nat.shiftRight_eq_div_pow, B32_eq, ← pow_mul]
  rw [hsh]
  set y := x / B32 ^ N
  have hpow : B32 ^ rj = B32 ^ c * B32 ^ (rj - c) := by rw [← pow_add]; congr 1; omega
  have hdiv_mod : (y % B32 ^ rj) / B32 ^ c = (y / B32 ^ c) % B32 ^ (rj - c) := by
    have hdecomp : y = y % B32 ^ rj + (y / B32 ^ rj) * (B32 ^ c * B32 ^ (rj - c)) := by
      rw [← hpow, mul_comm]; exact (Nat.mod_add_div y (B32 ^ rj)).symm
    have hydiv : y / B32 ^ c = (y % B32 ^ rj) / B32 ^ c + (y / B32 ^ rj) * B32 ^ (rj - c) := by
      conv_lhs => rw [hdecomp]
      rw [mul_left_comm (y / B32 ^ rj) (B32 ^ c) (B32 ^ (rj - c)),
          Nat.add_mul_div_left _ _ (pow_pos B32_pos c)]
    rw [hydiv, Nat.add_mul_mod_self_right]; symm; rw [Nat.mod_eq_of_lt]
    exact (Nat.div_lt_iff_lt_mul (pow_pos B32_pos c)).mpr
      (by rw [mul_comm, ← hpow]; exact Nat.mod_lt y (pow_pos B32_pos rj))
  have hmulB : B32 ^ (rj - c) = B32 * B32 ^ (rj - c - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hdiv_mod, hmulB, Nat.mod_mul_right_mod]
  simp only [y, Nat.div_div_eq_div_mul, ← pow_add]

/-- Cumulative offset `∑_{t < j} rem[t]`. -/
def remOff (rem : Array ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => remOff rem j + rem.getD j 0

lemma remOff_eq_foldl (rem : Array ℕ) (j : ℕ) :
    ((List.range j).map (fun t => rem.getD t 0)).foldl (· + ·) 0 = remOff rem j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    simp [remOff]

lemma remOff_mono (rem : Array ℕ) {a b : ℕ} (h : a ≤ b) : remOff rem a ≤ remOff rem b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

/-- Decode a global Schur column index `k < remOff rem u` into `(j, c)` with `j < u`,
`c < rem.getD j 0`, and `remOff rem j + c = k`. -/
def schurDecodeAux (rem : Array ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, k => (0, k)
  | j + 1, k =>
      if remOff rem j ≤ k then (j, k - remOff rem j)
      else schurDecodeAux rem j k

lemma schurDecodeAux_spec (rem : Array ℕ) :
    ∀ u k, k < remOff rem u →
      let p := schurDecodeAux rem u k
      p.1 < u ∧ p.2 < rem.getD p.1 0 ∧ remOff rem p.1 + p.2 = k
  | 0, k, hk => by simp [remOff] at hk
  | u + 1, k, hk => by
      simp only [schurDecodeAux]
      by_cases hge : remOff rem u ≤ k
      · simp only [hge, ↓reduceIte]
        simp only [remOff] at hk
        exact ⟨Nat.lt_succ_self u, by omega, by omega⟩
      · simp only [hge, ↓reduceIte]
        have hih := schurDecodeAux_spec rem u k (by omega)
        exact ⟨Nat.lt_succ_of_lt hih.1, hih.2.1, hih.2.2⟩

lemma schurDecodeAux_unique (rem : Array ℕ) {u j c : ℕ} (hj : j < u) (hc : c < rem.getD j 0) :
    schurDecodeAux rem u (remOff rem j + c) = (j, c) := by
  have hk : remOff rem j + c < remOff rem u := by
    have h1 : remOff rem (j + 1) ≤ remOff rem u := remOff_mono rem hj
    simp only [remOff] at h1
    omega
  have hspec := schurDecodeAux_spec rem u (remOff rem j + c) hk
  set p := schurDecodeAux rem u (remOff rem j + c)
  have hp1 : p.1 = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : remOff rem (p.1 + 1) ≤ remOff rem j := remOff_mono rem hlt
      simp only [remOff] at h1
      omega
    · have h1 : remOff rem (j + 1) ≤ remOff rem p.1 := remOff_mono rem hgt
      simp only [remOff] at h1
      omega
  have hp2 : p.2 = c := by
    have h := hspec.2.2
    rw [hp1] at h
    omega
  exact Prod.ext hp1 hp2

/-! ## Section 4: `V_det_ne_zero` and Exact Block-Schur `verifyTemplateAll` -/

/-- `V_det_ne_zero` directly from a single `checkMatMulId` on `evalVPack spec spec.N`. -/
theorem V_det_ne_zero_of_check {spec : TemplateSpec} {vInvChunks : Array ℕ}
    (hwf : specWellFormed spec) (hN256 : spec.N ≤ 256)
    (hchk : checkMatMulId spec.N 16 (evalVPack spec spec.N) vInvChunks = true) :
    (Matrix.of fun r c : Fin spec.N => (evalV (R := ℝ) spec r.val).coeff c.val).det ≠ 0 := by
  let M_int : Matrix (Fin spec.N) (Fin spec.N) ℤ :=
    Matrix.of fun r c => (evalV (R := ℤ) spec r.val).coeff c.val
  have hreal : (Matrix.of fun r c : Fin spec.N => (evalV (R := ℝ) spec r.val).coeff c.val) =
      M_int.map (Int.castRingHom ℝ) := by
    ext r c
    rw [Matrix.map_apply]
    simp only [Matrix.of_apply, M_int]
    rw [← coeff_map, map_evalV]
  rw [hreal]
  apply det_real_ne_zero_of_zmod M_int
  have hzmod : M_int.map (Int.castRingHom (ZMod 1009)) =
      matOfRows spec.N spec.N (evalVPack spec spec.N) := by
    ext r c
    rw [Matrix.map_apply]
    simp only [Matrix.of_apply, M_int, matOfRows]
    rw [← coeff_map, map_evalV, ← coeff_evalVPack hN256 hwf r.val r.isLt c.val c.isLt]
  rw [hzmod]
  exact det_ne_zero_of_checkMatMulId hchk

/-- Row descriptors owned exclusively by output `j` (exact order matching `find_all_8_witnesses.py`). -/
def ownedRowDescs (spec : TemplateSpec) (j : ℕ) : Array RowDesc :=
  let init := ((List.range spec.N).map fun r => RowDesc.readout j r).toArray
  (List.range spec.tgtGates.size).reverse.foldl (fun acc k =>
    if spec.owner.getD k (-1) == (j : Int) then
      let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
      let acc1 := (List.range g.nPrev).foldl (fun a t => a.push (RowDesc.gateSide k false t)) acc
      (List.range g.nPrev).foldl (fun a t => a.push (RowDesc.gateSide k true t)) acc1
    else acc) init

/-- Shared row descriptors (`owner[k] < 0`, exact order matching `find_all_8_witnesses.py`). -/
def sharedRowDescs (spec : TemplateSpec) : Array RowDesc :=
  (List.range spec.tgtGates.size).reverse.foldl (fun acc k =>
    if spec.owner.getD k (-1) < 0 then
      let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
      let acc1 := (List.range g.nPrev).foldl (fun a t => a.push (RowDesc.gateSide k false t)) acc
      (List.range g.nPrev).foldl (fun a t => a.push (RowDesc.gateSide k true t)) acc1
    else acc) #[]

/-- Compact inverse/Schur witness payload for one template row `i : Fin 8`. -/
structure TemplateWitnessData where
  M : ℕ
  owned : Array ℕ
  rem : Array ℕ
  K : ℕ
  vInvChunks : Array ℕ
  aInvChunks : Array (Array ℕ)
  xChunks : Array (Array ℕ)
  cxRows : Array (Array ℕ)
  sRows : Array ℕ
  sInvChunks : Array ℕ

/-- Computable `specWellFormed` check. -/
def checkSpecWellFormed (spec : TemplateSpec) : Bool :=
  decide (spec.w 0 + spec.srcGates.size = spec.N) &&
  decide (spec.tgtGates.size = spec.srcGates.size) &&
  (List.range spec.srcGates.size).all (fun k =>
    decide ((spec.srcGates.getD k ⟨0, [], [], [], []⟩).nPrev ≤ spec.w 0 + k)) &&
  (List.range spec.tgtGates.size).all (fun k =>
    decide ((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ≤ spec.w 0 + k)) &&
  (List.range spec.u).all (fun j => decide (spec.Ns 5 + j < spec.N))

lemma specWellFormed_of_check {spec : TemplateSpec} (h : checkSpecWellFormed spec = true) :
    specWellFormed spec := by
  simp only [checkSpecWellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, ?_, ?_, h5⟩
  · intro k hk
    have := h3 k hk
    simpa [Array.getD, hk] using this
  · intro k hk
    have := h4 k hk
    simpa [Array.getD, hk] using this

/-- Kernel-reducible array map (`(a.toList.map f).toArray`, avoiding `Array.mapM`/`Id.run`). -/
def arrMap {α β : Type*} (f : α → β) (a : Array α) : Array β :=
  (a.toList.map f).toArray

lemma getD_arrMap {α β : Type*} (f : α → β) (a : Array α) (r : ℕ) (d₀ : α) (d : β)
    (hr : r < a.size) : (arrMap f a).getD r d = f (a.getD r d₀) := by
  simp [arrMap, Array.getD, hr]

/-- Assemble the `K × K` packed matrix `D` from `sharedRowDescs` by placing each output `j`'s
`rem[j]` Schur columns (`[N .. N + rem[j] - 1]`) at lane offset `remOff rem j`. -/
def buildDRows (spec : TemplateSpec) (M : ℕ) (vArr : Array ℕ) (adjArrs : Array (Array ℕ))
    (rem : Array ℕ) (shDescs : Array RowDesc) (i : Fin 8) : Array ℕ :=
  arrMap (fun rd =>
    (List.range spec.u).foldl (fun acc j =>
      let rj := rem.getD j 0
      let hj := initial i j
      let p := rowPolyPack spec M vArr adjArrs j hj rd
      let slice := takeSchurCols spec.N rj p
      acc + (slice <<< (32 * remOff rem j))) 0) shDescs

lemma lane_buildDRows_aux (spec : TemplateSpec) (M : ℕ) (vArr : Array ℕ) (adjArrs : Array (Array ℕ))
    (rem : Array ℕ) (i : Fin 8) (rd : RowDesc) :
    ∀ m,
      (∀ c, remOff rem m ≤ c →
        lane ((List.range m).foldl (fun acc j =>
          let rj := rem.getD j 0
          let hj := initial i j
          let p := rowPolyPack spec M vArr adjArrs j hj rd
          let slice := takeSchurCols spec.N rj p
          acc + (slice <<< (32 * remOff rem j))) 0) c = 0) ∧
      (∀ j < m, ∀ c < rem.getD j 0,
        lane ((List.range m).foldl (fun acc j' =>
          let rj := rem.getD j' 0
          let hj := initial i j'
          let p := rowPolyPack spec M vArr adjArrs j' hj rd
          let slice := takeSchurCols spec.N rj p
          acc + (slice <<< (32 * remOff rem j'))) 0) (remOff rem j + c) =
        lane (rowPolyPack spec M vArr adjArrs j (initial i j) rd) (spec.N + c))
  | 0 => ⟨fun _ _ => lane_zero _, fun _ hj => by omega⟩
  | m + 1 => by
      have ⟨hhi, hlo⟩ := lane_buildDRows_aux spec M vArr adjArrs rem i rd m
      set prev := (List.range m).foldl (fun acc j' =>
        let rj := rem.getD j' 0
        let hj := initial i j'
        let p := rowPolyPack spec M vArr adjArrs j' hj rd
        let slice := takeSchurCols spec.N rj p
        acc + (slice <<< (32 * remOff rem j'))) 0
      set rm := rem.getD m 0
      set slice := takeSchurCols spec.N rm (rowPolyPack spec M vArr adjArrs m (initial i m) rd)
      have hfold : (List.range (m + 1)).foldl (fun acc j' =>
          let rj := rem.getD j' 0
          let hj := initial i j'
          let p := rowPolyPack spec M vArr adjArrs j' hj rd
          let slice := takeSchurCols spec.N rj p
          acc + (slice <<< (32 * remOff rem j'))) 0 = prev + (slice <<< (32 * remOff rem m)) := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      have hprev_lt : prev < B32 ^ remOff rem m := by
        by_contra hge
        push Not at hge
        have hpos : 0 < prev / B32 ^ remOff rem m := Nat.div_pos hge (pow_pos B32_pos _)
        have hex : ∀ y : ℕ, 0 < y → ∃ d, (y / B32 ^ d) % B32 ≠ 0 := by
          intro y
          induction y using Nat.strongRecOn with
          | ind y ih =>
            intro hy
            by_cases hmod : y % B32 ≠ 0
            · exact ⟨0, by simpa using hmod⟩
            · push Not at hmod
              have hdiv_pos : 0 < y / B32 := by
                have hlt : B32 ≤ y := by
                  by_contra hlt; push Not at hlt
                  rw [Nat.mod_eq_of_lt hlt] at hmod; omega
                exact Nat.div_pos hlt B32_pos
              have hdiv_lt : y / B32 < y := Nat.div_lt_self hy (by unfold B32; omega)
              obtain ⟨d, hd⟩ := ih (y / B32) hdiv_lt hdiv_pos
              refine ⟨d + 1, ?_⟩
              rw [pow_succ', ← Nat.div_div_eq_div_mul]
              exact hd
        obtain ⟨d, hd⟩ := hex (prev / B32 ^ remOff rem m) hpos
        have hz := hhi (remOff rem m + d) (Nat.le_add_right _ _)
        rw [lane_eq_div_mod, pow_add, ← Nat.div_div_eq_div_mul] at hz
        exact hd hz
      have hshl : slice <<< (32 * remOff rem m) = slice * B32 ^ remOff rem m := by
        rw [Nat.shiftLeft_eq, B32_eq, ← pow_mul]
      have hlane_add : ∀ c, lane (prev + slice * B32 ^ remOff rem m) c =
          if c < remOff rem m then lane prev c else lane slice (c - remOff rem m) := by
        intro c
        rw [lane_eq_div_mod]
        by_cases hc : c < remOff rem m
        · simp only [hc, ↓reduceIte, lane_eq_div_mod]
          have hpow : B32 ^ remOff rem m = B32 ^ c * B32 ^ (remOff rem m - c) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, ← mul_assoc, mul_comm slice (B32 ^ c), mul_assoc,
              Nat.add_mul_div_left _ _ (pow_pos B32_pos c)]
          have hmulB : B32 ^ (remOff rem m - c) = B32 * B32 ^ (remOff rem m - c - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hmulB, ← mul_assoc, mul_comm slice B32, mul_assoc, Nat.add_mul_mod_self_left]
        · simp only [hc, ↓reduceIte, lane_eq_div_mod]
          have hpow : B32 ^ c = B32 ^ remOff rem m * B32 ^ (c - remOff rem m) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_right _ _ (pow_pos B32_pos _),
              Nat.div_eq_of_lt hprev_lt, zero_add]
      rw [hshl]
      constructor
      · intro c hc
        rw [hlane_add c]
        have hnot : ¬ c < remOff rem m := by simp only [remOff] at hc; omega
        simp only [hnot, ↓reduceIte, slice, takeSchurCols, lane_eq_div_mod]
        have hlt : (rowPolyPack spec M vArr adjArrs m (initial i m) rd >>> (32 * spec.N)) % B32 ^ rm <
            B32 ^ (c - remOff rem m) := by
          have h1 := Nat.mod_lt (rowPolyPack spec M vArr adjArrs m (initial i m) rd >>> (32 * spec.N))
            (pow_pos B32_pos rm)
          have h2 : B32 ^ rm ≤ B32 ^ (c - remOff rem m) :=
            Nat.pow_le_pow_right B32_pos (by simp only [remOff] at hc; omega)
          exact lt_of_lt_of_le h1 h2
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      · intro j hj c hc
        rw [hlane_add]
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · have hnot : ¬ remOff rem j + c < remOff rem j := by omega
          simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
          exact lane_takeSchurCols spec.N rm _ c hc
        · have hlt_off : remOff rem j + c < remOff rem m := by
            have h1 : remOff rem (j + 1) ≤ remOff rem m := remOff_mono rem hlt
            simp only [remOff] at h1; omega
          simp only [hlt_off, ↓reduceIte]
          exact hlo j hlt c hc

/-- Master computable verifier for template row `i : Fin 8`. -/
def verifyTemplateAll (i : Fin 8) (spec : TemplateSpec) (wit : TemplateWitnessData) : Bool :=
  let vArr := evalVPack spec wit.M
  let adjArrs := ((List.range spec.u).map fun j => evalAdjPack spec wit.M j).toArray
  let shDescs := sharedRowDescs spec
  let dRows := buildDRows spec wit.M vArr adjArrs wit.rem shDescs i
  decide (spec.rowIdx = i) &&
  decide (spec.N = N i) &&
  decide (spec.u = u i) &&
  decide (spec.L = template i) &&
  decide (spec.N ≤ wit.M) &&
  decide (wit.M ≤ 256) &&
  checkSpecWellFormed spec &&
  checkOwnerRouting spec &&
  decide (remOff wit.rem spec.u = wit.K) &&
  decide (shDescs.size = wit.K) &&
  (List.range wit.K).all (fun r => rowDescInBounds spec (shDescs.getD r (.readout 0 0))) &&
  checkMatMulId spec.N 16 (evalVPack spec spec.N) wit.vInvChunks &&
  (List.range spec.u).all (fun j =>
    let nj := wit.owned.getD j 0
    let rj := wit.rem.getD j 0
    let hj := initial i j
    let owDescs := ownedRowDescs spec j
    let owPolys := arrMap (fun rd => rowPolyPack spec wit.M vArr adjArrs j hj rd) owDescs
    let aRows := arrMap (fun p => dropSchurCols spec.N rj p) owPolys
    let bRows := arrMap (fun p => takeSchurCols spec.N rj p) owPolys
    let cRows := arrMap (fun rd => dropSchurCols spec.N rj (rowPolyPack spec wit.M vArr adjArrs j hj rd)) shDescs
    decide (hj ≤ wit.M) &&
    decide (spec.N ≤ nj) &&
    decide (nj + rj = hj) &&
    decide (owDescs.size = nj) &&
    (List.range nj).all (fun r =>
      let rd := owDescs.getD r (.readout 0 0)
      rowDescInBounds spec rd && rowDescOwnedBy spec j rd) &&
    checkMatMulId nj 16 aRows (wit.aInvChunks.getD j #[]) &&
    (if rj == 0 then true
     else
       checkMatMulEq nj nj rj 16 aRows (wit.xChunks.getD j #[]) bRows &&
       checkMatMulEq wit.K nj rj 16 cRows (wit.xChunks.getD j #[]) (wit.cxRows.getD j #[]))) &&
  checkSchurSub wit.K spec.u wit.rem dRows wit.sRows wit.cxRows &&
  checkMatMulId wit.K 16 wit.sRows wit.sInvChunks

/-! ## Section 5: Master Soundness Bridge `templateCert_of_verify` -/

/-- Helper: expressing `evalOut` as a finite linear combination over `RowIdx` of `rowPoly`. -/
lemma evalOut_of_vec {spec : TemplateSpec} (hwf : specWellFormed spec)
    {RowIdx : Type*} [Fintype RowIdx] [DecidableEq RowIdx]
    (rowAt : RowIdx → RowDesc) (hin : ∀ p, rowDescInBounds spec (rowAt p) = true)
    (v : RowIdx → ℝ) {j : ℕ} (hj : j < spec.u) :
    let lam : ℕ → ℕ → ℝ := fun j₀ r => ∑ p : RowIdx, if rowAt p = .readout j₀ r then v p else 0
    let μ1  : ℕ → ℕ → ℝ := fun k t  => ∑ p : RowIdx, if rowAt p = .gateSide k false t then v p else 0
    let μ2  : ℕ → ℕ → ℝ := fun k t  => ∑ p : RowIdx, if rowAt p = .gateSide k true t then v p else 0
    evalOut (R := ℝ) spec lam μ1 μ2 j =
      ∑ p : RowIdx, C (v p) * rowPoly (R := ℝ) spec j (rowAt p) := by
  intro lam μ1 μ2
  rw [evalOut_eq_adjoint_sum spec hwf lam μ1 μ2 hj]
  have h1 : (∑ r ∈ Finset.range spec.N, C (lam j r) * evalV (R := ℝ) spec r) =
      ∑ p : RowIdx, match rowAt p with
        | .readout _ _ => C (v p) * rowPoly (R := ℝ) spec j (rowAt p)
        | .gateSide _ _ _ => 0 := by
    have hstep : ∀ r ∈ Finset.range spec.N,
        C (lam j r) * evalV (R := ℝ) spec r =
        ∑ p : RowIdx, if rowAt p = .readout j r then C (v p) * evalV (R := ℝ) spec r else 0 := by
      intro r _
      dsimp only [lam]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := hin p
    cases hrd : rowAt p with
    | readout j₀ r₀ =>
      rw [hrd] at hp
      simp only [rowDescInBounds, decide_eq_true_eq] at hp
      dsimp only [rowPoly]
      by_cases hjj : j = j₀
      · subst hjj
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne
          have : ¬ RowDesc.readout j r₀ = RowDesc.readout j r := by intro h; cases h; exact hne rfl
          simp [this]
        · intro h; exact absurd (Finset.mem_range.mpr hp) h
      · simp only [hjj, ↓reduceIte, mul_zero]
        apply Finset.sum_eq_zero; intro r _
        have : ¬ RowDesc.readout j₀ r₀ = RowDesc.readout j r := by intro h; cases h; exact hjj rfl
        simp [this]
    | gateSide k side t =>
      apply Finset.sum_eq_zero; intro r _
      simp
  have h2 : (∑ k ∈ Finset.range spec.tgtGates.size,
        let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        ∑ t ∈ Finset.range g.nPrev,
          (C (μ1 k t) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t) +
           C (μ2 k t) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t))) =
      ∑ p : RowIdx, match rowAt p with
        | .readout _ _ => 0
        | .gateSide _ _ _ => C (v p) * rowPoly (R := ℝ) spec j (rowAt p) := by
    have hsplit : (∑ k ∈ Finset.range spec.tgtGates.size,
        let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        ∑ t ∈ Finset.range g.nPrev,
          (C (μ1 k t) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t) +
           C (μ2 k t) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t))) =
      ∑ p : RowIdx,
        ∑ k ∈ Finset.range spec.tgtGates.size,
          let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
          ∑ t ∈ Finset.range g.nPrev,
            ((if rowAt p = .gateSide k false t then
                C (v p) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t)
              else 0) +
             (if rowAt p = .gateSide k true t then
                C (v p) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t)
              else 0)) := by
      have hinner : ∀ k ∈ Finset.range spec.tgtGates.size,
          (let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
           ∑ t ∈ Finset.range g.nPrev,
             (C (μ1 k t) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t) +
              C (μ2 k t) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t))) =
          ∑ p : RowIdx,
            let g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
            ∑ t ∈ Finset.range g.nPrev,
              ((if rowAt p = .gateSide k false t then
                  C (v p) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t)
                else 0) +
               (if rowAt p = .gateSide k true t then
                  C (v p) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t)
                else 0)) := by
        intro k _
        dsimp only
        set g := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
        have ht_step : ∀ t ∈ Finset.range g.nPrev,
            (C (μ1 k t) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t) +
             C (μ2 k t) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t)) =
            ∑ p : RowIdx,
              ((if rowAt p = .gateSide k false t then
                  C (v p) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D1 * evalV spec t)
                else 0) +
               (if rowAt p = .gateSide k true t then
                  C (v p) * (evalAdj (R := ℝ) spec j (spec.w 0 + k) * polyOfList g.D2 * evalV spec t)
                else 0)) := by
          intro t _
          dsimp only [μ1, μ2]
          rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1 <;> (split_ifs <;> simp)
        rw [Finset.sum_congr rfl ht_step, Finset.sum_comm]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rw [hsplit]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := hin p
    cases hrd : rowAt p with
    | readout j₀ r₀ =>
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro t _
      simp
    | gateSide k₀ side t₀ =>
      rw [hrd] at hp
      simp only [rowDescInBounds, Bool.and_eq_true, decide_eq_true_eq] at hp
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single t₀]
        · cases side <;> simp [rowPoly]
        · intro t _ hne
          have h1 : ¬ RowDesc.gateSide k₀ side t₀ = RowDesc.gateSide k₀ false t := by
            intro h; cases h; exact hne rfl
          have h2 : ¬ RowDesc.gateSide k₀ side t₀ = RowDesc.gateSide k₀ true t := by
            intro h; cases h; exact hne rfl
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_range.mpr hp.2) h
      · intro k _ hne
        apply Finset.sum_eq_zero; intro t _
        have h1 : ¬ RowDesc.gateSide k₀ side t₀ = RowDesc.gateSide k false t := by
          intro h; cases h; exact hne rfl
        have h2 : ¬ RowDesc.gateSide k₀ side t₀ = RowDesc.gateSide k true t := by
          intro h; cases h; exact hne rfl
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_range.mpr hp.1) h
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases rowAt p <;> simp

/-- **Master Soundness Construction**: a single `rfl` check of `verifyTemplateAll i spec wit = true`
produces a complete, `--trust=0` `TemplateCert i` over `ℝ`! -/
noncomputable def templateCert_of_verify {i : Fin 8} {spec : TemplateSpec} {wit : TemplateWitnessData}
    (h : verifyTemplateAll i spec wit = true) : TemplateCert i := by
  dsimp only [verifyTemplateAll] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrow, hN⟩, hu⟩, hL⟩, hNM⟩, hM256⟩, hwf_b⟩, hroute⟩, hremOff⟩, hsh_sz⟩,
      hsh_in⟩, hVchk⟩, hblocks⟩, hschur⟩, hSinv⟩ := h
  have hwf : specWellFormed spec := specWellFormed_of_check hwf_b
  have hN256 : spec.N ≤ 256 := le_trans hNM hM256
  have hVdet := V_det_ne_zero_of_check hwf hN256 hVchk
  refine ⟨spec, hrow, hN, hu, hL, hwf, hVdet, ?_⟩
  set vArr := evalVPack spec wit.M
  set adjArrs := ((List.range spec.u).map fun j => evalAdjPack spec wit.M j).toArray
  set shDescs := sharedRowDescs spec
  set ownedFn : Fin spec.u → ℕ := fun j => wit.owned.getD j.val 0
  let RowIdx := (Σ j : Fin spec.u, Fin (ownedFn j)) ⊕ Fin wit.K
  let rowAt : RowIdx → RowDesc := fun p =>
    match p with
    | Sum.inl ⟨j, r⟩ => (ownedRowDescs spec j.val).getD r.val (.readout 0 0)
    | Sum.inr r => shDescs.getD r.val (.readout 0 0)
  have hrowAt_in : ∀ p : RowIdx, rowDescInBounds spec (rowAt p) = true := by
    rintro (⟨j, r⟩ | r)
    · exact ((hblocks j.val j.isLt).1.1.2 r.val r.isLt).1
    · exact hsh_in r.val r.isLt
  let colMap (j : Fin spec.u) (c : ℕ) : ℕ :=
    if c < spec.N then c else c + wit.rem.getD j.val 0
  let colSpec : RowIdx → Fin spec.u × ℕ := fun q =>
    match q with
    | Sum.inl ⟨j, c⟩ => (j, colMap j c.val)
    | Sum.inr k =>
        let dec := schurDecodeAux wit.rem spec.u k.val
        have hdec := schurDecodeAux_spec wit.rem spec.u k.val (by rw [hremOff]; exact k.isLt)
        (⟨dec.1, hdec.1⟩, spec.N + dec.2)
  let J_int : Matrix RowIdx RowIdx ℤ := Matrix.of fun p q =>
    (rowPoly (R := ℤ) spec (colSpec q).1.val (rowAt p)).coeff (colSpec q).2
  have hJ_zmod_det : (J_int.map (Int.castRingHom (ZMod 1009))).det ≠ 0 := by
    have : Fact (1 < 1009) := ⟨by decide⟩
    let A : ∀ j : Fin spec.u, Matrix (Fin (ownedFn j)) (Fin (ownedFn j)) (ZMod 1009) :=
      fun j r c => (rowPoly (R := ZMod 1009) spec j.val (rowAt (Sum.inl ⟨j, r⟩))).coeff (colMap j c.val)
    let Ainv : ∀ j : Fin spec.u, Matrix (Fin (ownedFn j)) (Fin (ownedFn j)) (ZMod 1009) :=
      fun j => matOfChunks (ownedFn j) (ownedFn j) 16 (wit.aInvChunks.getD j.val #[])
    let B : ∀ j : Fin spec.u, Matrix (Fin (ownedFn j)) (Fin wit.K) (ZMod 1009) :=
      fun j r k => (rowPoly (R := ZMod 1009) spec (colSpec (Sum.inr k)).1.val
        (rowAt (Sum.inl ⟨j, r⟩))).coeff (colSpec (Sum.inr k)).2
    let X : ∀ j : Fin spec.u, Matrix (Fin (ownedFn j)) (Fin wit.K) (ZMod 1009) :=
      fun j r k =>
        let dec := schurDecodeAux wit.rem spec.u k.val
        if hdec : dec.1 = j.val then
          if hlt : dec.2 < wit.rem.getD j.val 0 then
            matOfChunks (ownedFn j) (wit.rem.getD j.val 0) 16 (wit.xChunks.getD j.val #[]) r ⟨dec.2, hlt⟩
          else 0
        else 0
    let C : ∀ j : Fin spec.u, Matrix (Fin wit.K) (Fin (ownedFn j)) (ZMod 1009) :=
      fun j r c => (rowPoly (R := ZMod 1009) spec j.val (rowAt (Sum.inr r))).coeff (colMap j c.val)
    let D : Matrix (Fin wit.K) (Fin wit.K) (ZMod 1009) :=
      fun r k => (rowPoly (R := ZMod 1009) spec (colSpec (Sum.inr k)).1.val
        (rowAt (Sum.inr r))).coeff (colSpec (Sum.inr k)).2
    let Sinv : Matrix (Fin wit.K) (Fin wit.K) (ZMod 1009) :=
      matOfChunks wit.K wit.K 16 wit.sInvChunks
    have hJ_eq : J_int.map (Int.castRingHom (ZMod 1009)) =
        fromBlocks (KronMat.blockDiag A) (fun p k => B p.1 p.2 k) (fun k p => C p.1 k p.2) D := by
      ext p q
      rw [Matrix.map_apply]
      cases p with
      | inl p =>
        cases q with
        | inl q =>
          rcases p with ⟨pj, pr⟩; rcases q with ⟨qj, qr⟩
          simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl]
          simp only [Matrix.of_apply, J_int, KronMat.blockDiag, colSpec]
          rw [← coeff_map, map_rowPoly]
          by_cases heq : pj = qj
          · subst heq; simp [A]
          · simp only [heq, ↓reduceDIte]
            have hown := ((hblocks pj.val pj.isLt).1.1.2 pr.val pr.isLt).2
            have hin_p := hrowAt_in (Sum.inl ⟨pj, pr⟩)
            have hzero := rowPoly_eq_zero_of_ownedBy_ne (R := ZMod 1009) hwf hroute
              qj.isLt (fun h => heq (Fin.ext h.symm)) hin_p hown
            rw [hzero, coeff_zero]
        | inr k =>
          simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
          simp only [Matrix.of_apply, J_int, B]
          rw [← coeff_map, map_rowPoly]
      | inr r =>
        cases q with
        | inl q =>
          simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
          simp only [Matrix.of_apply, J_int, C, colSpec]
          rw [← coeff_map, map_rowPoly]
        | inr k =>
          simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inr]
          simp only [Matrix.of_apply, J_int, D]
          rw [← coeff_map, map_rowPoly]
    rw [hJ_eq]
    have hA_eq : ∀ j : Fin spec.u,
        A j = matOfRows (ownedFn j) (ownedFn j)
          (arrMap (fun p => dropSchurCols spec.N (wit.rem.getD j.val 0) p)
            (arrMap (fun rd => rowPolyPack spec wit.M vArr adjArrs j.val (initial i j.val) rd)
              (ownedRowDescs spec j.val))) := by
      intro j
      have hbj := hblocks j.val j.isLt
      have hhj_le : initial i j.val ≤ wit.M := hbj.1.1.1.1.1.1
      have hnj_rj : ownedFn j + wit.rem.getD j.val 0 = initial i j.val := hbj.1.1.1.1.2
      have how_sz : (ownedRowDescs spec j.val).size = ownedFn j := hbj.1.1.1.2
      ext r c
      simp only [A, matOfRows]
      have hget : (arrMap (fun p => dropSchurCols spec.N (wit.rem.getD j.val 0) p)
            (arrMap (fun rd => rowPolyPack spec wit.M vArr adjArrs j.val (initial i j.val) rd)
              (ownedRowDescs spec j.val))).getD r.val 0 =
          dropSchurCols spec.N (wit.rem.getD j.val 0)
            (rowPolyPack spec wit.M vArr adjArrs j.val (initial i j.val) (rowAt (Sum.inl ⟨j, r⟩))) := by
        simp [arrMap, rowAt, Array.getD, how_sz, r.isLt]
      rw [hget, lane_dropSchurCols]
      have hcm_lt : colMap j c.val < initial i j.val := by
        dsimp only [colMap]; split_ifs <;> omega
      exact (coeff_rowPolyPack hM256 hhj_le j.isLt hwf _ (hrowAt_in (Sum.inl ⟨j, r⟩)) _ hcm_lt).symm
    have hA_inv : ∀ j : Fin spec.u, A j * Ainv j = 1 := by
      intro j
      rw [hA_eq j]
      exact matMul_eq_one_of_checkMatMulId (hblocks j.val j.isLt).1.2
    have hAX_eq : ∀ j : Fin spec.u, A j * X j = B j := by
      intro j
      have hbj := hblocks j.val j.isLt
      have hhj_le : initial i j.val ≤ wit.M := hbj.1.1.1.1.1.1
      have hN_le : spec.N ≤ ownedFn j := hbj.1.1.1.1.1.2
      have hnj_rj : ownedFn j + wit.rem.getD j.val 0 = initial i j.val := hbj.1.1.1.1.2
      have how_sz : (ownedRowDescs spec j.val).size = ownedFn j := hbj.1.1.1.2
      ext r k
      set dec := schurDecodeAux wit.rem spec.u k.val
      have hdec := schurDecodeAux_spec wit.rem spec.u k.val (by rw [hremOff]; exact k.isLt)
      by_cases hdj : dec.1 = j.val
      · have hlt : dec.2 < wit.rem.getD j.val 0 := by rw [← hdj]; exact hdec.2.1
        have hrj_pos : wit.rem.getD j.val 0 ≠ 0 := by omega
        have hbeq : (wit.rem.getD j.val 0 == 0) = false :=
          Bool.eq_false_iff.mpr (by simpa using hrj_pos)
        have hmul_chk := hbj.2
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hmul_chk
        have hAX_slim := matMul_eq_of_checkMatMulEq hmul_chk.1
        have hcol_eq : (A j * X j) r k =
            (matOfRows (ownedFn j) (ownedFn j)
              (arrMap (fun p => dropSchurCols spec.N (wit.rem.getD j.val 0) p)
                (arrMap (fun rd => rowPolyPack spec wit.M vArr adjArrs j.val (initial i j.val) rd)
                  (ownedRowDescs spec j.val))) *
             matOfChunks (ownedFn j) (wit.rem.getD j.val 0) 16 (wit.xChunks.getD j.val #[])) r ⟨dec.2, hlt⟩ := by
          rw [hA_eq j, Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          dsimp only [X]
          change (if hdec : dec.1 = j.val then if hlt' : dec.2 < wit.rem.getD j.val 0 then _ else 0 else 0) = _
          simp only [hdj, ↓reduceDIte, hlt]; rfl
        rw [hcol_eq, hAX_slim]
        simp only [matOfRows, B, colSpec]
        have hget : (arrMap (fun p => takeSchurCols spec.N (wit.rem.getD j.val 0) p)
              (arrMap (fun rd => rowPolyPack spec wit.M vArr adjArrs j.val (initial i j.val) rd)
                (ownedRowDescs spec j.val))).getD r.val 0 =
            takeSchurCols spec.N (wit.rem.getD j.val 0)
              (rowPolyPack spec wit.M vArr adjArrs j.val (initial i j.val) (rowAt (Sum.inl ⟨j, r⟩))) := by
          simp [arrMap, rowAt, Array.getD, how_sz, r.isLt]
        rw [hget, lane_takeSchurCols spec.N (wit.rem.getD j.val 0) _ dec.2 hlt]
        have hNc_lt : spec.N + dec.2 < initial i j.val := by omega
        have hcoeff := coeff_rowPolyPack hM256 hhj_le j.isLt hwf _ (hrowAt_in (Sum.inl ⟨j, r⟩)) _ hNc_lt
        rw [hcoeff]
        simp only [dec, hdj]
      · have hlhs : (A j * X j) r k = 0 := by
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero; intro t _
          dsimp only [X]
          change _ * (if hdec : dec.1 = j.val then if hlt' : dec.2 < wit.rem.getD j.val 0 then _ else 0 else 0) = 0
          simp only [hdj, ↓reduceDIte, mul_zero]
        have hrhs : B j r k = 0 := by
          simp only [B, colSpec]
          have hown := (hbj.1.1.2 r.val r.isLt).2
          have hzero := rowPoly_eq_zero_of_ownedBy_ne (R := ZMod 1009) hwf hroute
            hdec.1 hdj (hrowAt_in (Sum.inl ⟨j, r⟩)) hown
          rw [hzero, coeff_zero]
        rw [hlhs, hrhs]
    have hS_eq : D - ∑ j : Fin spec.u, C j * X j = matOfRows wit.K wit.K wit.sRows := by
      simp only [checkSchurSub, List.all_eq_true, List.mem_range, beq_iff_eq] at hschur
      ext r k
      set dec := schurDecodeAux wit.rem spec.u k.val
      have hdec := schurDecodeAux_spec wit.rem spec.u k.val (by rw [hremOff]; exact k.isLt)
      let j₀ : Fin spec.u := ⟨dec.1, hdec.1⟩
      have hc_lt : dec.2 < wit.rem.getD j₀.val 0 := hdec.2.1
      have hoff_eq : remOff wit.rem j₀.val + dec.2 = k.val := hdec.2.2
      have hsum_cx : (∑ j : Fin spec.u, C j * X j) r k = (C j₀ * X j₀) r k := by
        rw [Matrix.sum_apply, Finset.sum_eq_single j₀]
        · intro j _ hne
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero; intro t _
          have hne' : dec.1 ≠ j.val := fun h => hne (Fin.ext h.symm)
          dsimp only [X]
          change _ * (if hdec : dec.1 = j.val then if hlt' : dec.2 < wit.rem.getD j.val 0 then _ else 0 else 0) = 0
          simp only [hne', ↓reduceDIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [Matrix.sub_apply, hsum_cx]
      have hbj₀ := hblocks j₀.val j₀.isLt
      have hhj₀_le : initial i j₀.val ≤ wit.M := hbj₀.1.1.1.1.1.1
      have hN_le : spec.N ≤ ownedFn j₀ := hbj₀.1.1.1.1.1.2
      have hnj_rj : ownedFn j₀ + wit.rem.getD j₀.val 0 = initial i j₀.val := hbj₀.1.1.1.1.2
      have hrj_pos : wit.rem.getD j₀.val 0 ≠ 0 := by omega
      have hbeq : (wit.rem.getD j₀.val 0 == 0) = false :=
        Bool.eq_false_iff.mpr (by simpa using hrj_pos)
      have hmul_chk := hbj₀.2
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hmul_chk
      have hCX_slim := matMul_eq_of_checkMatMulEq hmul_chk.2
      have hC_eq : C j₀ = matOfRows wit.K (ownedFn j₀)
          (arrMap (fun rd => dropSchurCols spec.N (wit.rem.getD j₀.val 0)
            (rowPolyPack spec wit.M vArr adjArrs j₀.val (initial i j₀.val) rd)) shDescs) := by
        ext r' c'
        simp only [C, matOfRows]
        have hget : (arrMap (fun rd => dropSchurCols spec.N (wit.rem.getD j₀.val 0)
              (rowPolyPack spec wit.M vArr adjArrs j₀.val (initial i j₀.val) rd)) shDescs).getD r'.val 0 =
            dropSchurCols spec.N (wit.rem.getD j₀.val 0)
              (rowPolyPack spec wit.M vArr adjArrs j₀.val (initial i j₀.val) (rowAt (Sum.inr r'))) := by
          simp [arrMap, rowAt, Array.getD, hsh_sz, r'.isLt]
        rw [hget, lane_dropSchurCols]
        have hcm_lt : colMap j₀ c'.val < initial i j₀.val := by
          dsimp only [colMap]; split_ifs <;> omega
        exact (coeff_rowPolyPack hM256 hhj₀_le j₀.isLt hwf _ (hrowAt_in (Sum.inr r')) _ hcm_lt).symm
      have hCX_val : (C j₀ * X j₀) r k =
          ((lane ((wit.cxRows.getD j₀.val #[]).getD r.val 0) dec.2 : ℕ) : ZMod 1009) := by
        have h1 : (C j₀ * X j₀) r k =
            (matOfRows wit.K (ownedFn j₀)
              (arrMap (fun rd => dropSchurCols spec.N (wit.rem.getD j₀.val 0)
                (rowPolyPack spec wit.M vArr adjArrs j₀.val (initial i j₀.val) rd)) shDescs) *
             matOfChunks (ownedFn j₀) (wit.rem.getD j₀.val 0) 16 (wit.xChunks.getD j₀.val #[])) r ⟨dec.2, hc_lt⟩ := by
          rw [hC_eq, Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          dsimp only [X]
          change (if hdec : dec.1 = j₀.val then if hlt' : dec.2 < wit.rem.getD j₀.val 0 then _ else 0 else 0) = _
          have hdj0 : dec.1 = j₀.val := rfl
          simp only [hdj0, ↓reduceDIte, hc_lt]; rfl
        rw [h1, hCX_slim]; rfl
      have hD_val : D r k =
          ((lane ((buildDRows spec wit.M vArr adjArrs wit.rem shDescs i).getD r.val 0) k.val : ℕ) : ZMod 1009) := by
        simp only [D, colSpec]
        have hgetD : (buildDRows spec wit.M vArr adjArrs wit.rem shDescs i).getD r.val 0 =
            (List.range spec.u).foldl (fun acc j =>
              let rj := wit.rem.getD j 0
              let hj := initial i j
              let p := rowPolyPack spec wit.M vArr adjArrs j hj (rowAt (Sum.inr r))
              let slice := takeSchurCols spec.N rj p
              acc + (slice <<< (32 * remOff wit.rem j))) 0 := by
          simp [buildDRows, arrMap, rowAt, Array.getD, hsh_sz, r.isLt]
        rw [hgetD]
        conv_rhs => rw [← hoff_eq]
        rw [(lane_buildDRows_aux spec wit.M vArr adjArrs wit.rem i (rowAt (Sum.inr r)) spec.u).2
              j₀.val j₀.isLt dec.2 hc_lt]
        have hNc_lt : spec.N + dec.2 < initial i j₀.val := by omega
        exact (coeff_rowPolyPack hM256 hhj₀_le j₀.isLt hwf _ (hrowAt_in (Sum.inr r)) _ hNc_lt).symm
      rw [hD_val, hCX_val]
      simp only [matOfRows]
      have hsub_eq := hschur r.val r.isLt j₀.val j₀.isLt dec.2 hc_lt
      rw [remOff_eq_foldl, hoff_eq] at hsub_eq
      set dv := lane ((buildDRows spec wit.M vArr adjArrs wit.rem shDescs i).getD r.val 0) k.val % 1009
      set cv := lane ((wit.cxRows.getD j₀.val #[]).getD r.val 0) dec.2 % 1009
      have hdv : ((lane ((buildDRows spec wit.M vArr adjArrs wit.rem shDescs i).getD r.val 0) k.val : ℕ) : ZMod 1009) =
          (dv : ZMod 1009) := (ZMod.natCast_mod _ 1009).symm
      have hcv : ((lane ((wit.cxRows.getD j₀.val #[]).getD r.val 0) dec.2 : ℕ) : ZMod 1009) =
          (cv : ZMod 1009) := (ZMod.natCast_mod _ 1009).symm
      have hsv : ((lane (wit.sRows.getD r.val 0) k.val : ℕ) : ZMod 1009) =
          ((lane (wit.sRows.getD r.val 0) k.val % 1009 : ℕ) : ZMod 1009) := (ZMod.natCast_mod _ 1009).symm
      rw [hdv, hcv, hsv, ← hsub_eq]; rw [ZMod.natCast_mod (dv + 1009 - cv) 1009]
      have hcv_le : cv ≤ 1009 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
      have h1009 : ((1009 : ℕ) : ZMod 1009) = 0 := by decide
      have hadd : (dv + 1009 - cv) + cv = dv + 1009 := by omega
      have hcast : (((dv + 1009 - cv : ℕ) : ZMod 1009) + (cv : ZMod 1009)) = (dv : ZMod 1009) := by
        rw [← Nat.cast_add, hadd, Nat.cast_add, h1009, add_zero]
      exact (eq_sub_of_add_eq hcast).symm
    have hS_inv : (D - ∑ j : Fin spec.u, C j * X j) * Sinv = 1 := by
      rw [hS_eq]
      exact matMul_eq_one_of_checkMatMulId hSinv
    exact det_multiBlock_schur_ne_zero A Ainv B X C D Sinv hA_inv hAX_eq hS_inv
  have hJ_real_det : (J_int.map (Int.castRingHom ℝ)).det ≠ 0 :=
    det_real_ne_zero_of_zmod J_int hJ_zmod_det
  set J_real : Matrix RowIdx RowIdx ℝ := J_int.map (Int.castRingHom ℝ)
  have hJt_det : J_realᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hJ_real_det
  intro Q
  let qVec : RowIdx → ℝ := fun q => (Q (colSpec q).1).coeff (colSpec q).2
  let v : RowIdx → ℝ := J_realᵀ⁻¹.mulVec qVec
  let lam : ℕ → ℕ → ℝ := fun j₀ r => ∑ p : RowIdx, if rowAt p = .readout j₀ r then v p else 0
  let μ1  : ℕ → ℕ → ℝ := fun k t  => ∑ p : RowIdx, if rowAt p = .gateSide k false t then v p else 0
  let μ2  : ℕ → ℕ → ℝ := fun k t  => ∑ p : RowIdx, if rowAt p = .gateSide k true t then v p else 0
  refine ⟨lam, μ1, μ2, fun j c hc => ?_⟩
  have hmul : J_realᵀ.mulVec v = qVec := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJt_det),
        Matrix.one_mulVec]
  have hbj := hblocks j.val j.isLt
  have hN_le : spec.N ≤ ownedFn j := hbj.1.1.1.1.1.2
  have hnj_rj : ownedFn j + wit.rem.getD j.val 0 = initial i j.val := hbj.1.1.1.1.2
  have hex_q : ∃ q : RowIdx, colSpec q = (j, c) := by
    by_cases h1 : c < spec.N
    · refine ⟨Sum.inl ⟨j, ⟨c, by omega⟩⟩, ?_⟩
      simp [colSpec, colMap, h1]
    · by_cases h2 : c < spec.N + wit.rem.getD j.val 0
      · set c' := c - spec.N
        have hc'_lt : c' < wit.rem.getD j.val 0 := by omega
        have hk_lt : remOff wit.rem j.val + c' < wit.K := by
          rw [← hremOff]
          have h1' : remOff wit.rem (j.val + 1) ≤ remOff wit.rem spec.u := remOff_mono wit.rem j.isLt
          simp only [remOff] at h1'; omega
        refine ⟨Sum.inr ⟨remOff wit.rem j.val + c', hk_lt⟩, ?_⟩
        simp only [colSpec]
        have hdec_eq := schurDecodeAux_unique wit.rem j.isLt hc'_lt
        ext
        · simp [hdec_eq]
        · simp [hdec_eq, c']; omega
      · refine ⟨Sum.inl ⟨j, ⟨c - wit.rem.getD j.val 0, by omega⟩⟩, ?_⟩
        dsimp only [colSpec, colMap]
        have hnot : ¬ (c - wit.rem.getD j.val 0 < spec.N) := by omega
        simp only [hnot, ↓reduceIte]
        have hadd : c - wit.rem.getD j.val 0 + wit.rem.getD j.val 0 = c := by omega
        exact Prod.ext rfl hadd
  obtain ⟨q, hq⟩ := hex_q
  have heval := evalOut_of_vec hwf rowAt hrowAt_in v j.isLt
  have hcoeff : (evalOut (R := ℝ) spec lam μ1 μ2 j.val).coeff c = (J_realᵀ.mulVec v) q := by
    rw [heval, finsetSum_coeff, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_C_mul, Matrix.transpose_apply]
    dsimp only [J_real]
    rw [Matrix.map_apply]
    simp only [Matrix.of_apply, J_int, hq]
    rw [← coeff_map, map_rowPoly, mul_comm]
  rw [hcoeff, hmul]
  simp [qVec, hq]

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateBridge
