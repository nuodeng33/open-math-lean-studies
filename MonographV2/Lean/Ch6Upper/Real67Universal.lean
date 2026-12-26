module

public import Ch6Upper.Real67Soundness
public import Ch6Upper.Real67Certs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Full-Degree Universal Realization from `REAL-SPECTRA-67` Certificates

Completes Leaf B (`REAL-SPECTRA-67.md` §§2–3, pp. 118–120):
1. Proves soundness of `extractNonpivotJets174`, `transposeInt`, `accumPrecond174`, and
   `checkStepAndDefect174`, feeding `BoxInverse.weighted_box_analytic_inverse` on the
   `δ = 2^-72` box to obtain a regular preimage `uStar` with `Φ uStar = 0` and
   `Function.Bijective (fderiv ℝ Φ uStar)`.
2. Constructs the `(r + 1)`-parameter full readout map
   `(c0, cOld, u, cr) ↦ c0 · 1 + ∑_{t < m} cOld_t · W_{old_t}(u) + cr · topR(u)`,
   proves block-triangular Fréchet derivative bijectivity at `(0, 0, uStar, 1)`, and invokes
   `exact_coverage_of_local_monomial` to establish `Spectra.Universal rec.m rec.r` for every
   certified record.
3. Instantiates `Spectra.Universal 7 r` for `r = 33..40` and `universal_seven_through_forty`
   for all `r ≤ 40` (combining `.core_lib`'s `Spectra.through_twenty_eight`, `Spectra.thirty`,
   and `Spectra.thirty_two`).
-/

@[expose] public section

namespace Ch6Upper.Real67

open MultiplicationBudget MatrixCertificates.Dyadic Polynomial
open Ch6Upper.BoxInverse
open scoped Matrix

noncomputable section

/-! ### 0. Analyticity into `VecN k` and Polynomial Sum Coefficients -/

private lemma analyticAt_vecN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : E → VecN k} {x : E}
    (hf : ∀ i : Fin k, AnalyticAt ℝ (fun y => f y i) x) :
    AnalyticAt ℝ f x := by
  have hdecomp : f = fun y =>
      ∑ i : Fin k, (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i) (f y i) := by
    funext y; ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  suffices hsum : ∀ s : Finset (Fin k), AnalyticAt ℝ
      (fun y => ∑ i ∈ s, (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i) (f y i)) x from
    hsum Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | @insert i s hi ih =>
    have hfn : (fun y => ∑ j ∈ insert i s,
          (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) j) (f y j)) =
        fun y => (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i) (f y i) +
          ∑ j ∈ s, (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) j) (f y j) := by
      funext y; exact Finset.sum_insert hi
    rw [hfn]
    have hci : AnalyticAt ℝ
        (((ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i) : ℝ →L[ℝ] VecN k) ∘ fun y => f y i) x :=
      AnalyticAt.comp ((ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i).analyticAt (f x i)) (hf i)
    exact hci.add ih

private lemma fin_sum_cast {α : Type*} [AddCommMonoid α] {k m : ℕ} (h : k = m) (f : ℕ → α) :
    (∑ i : Fin k, f i.val) = ∑ j : Fin m, f j.val := by
  subst h; rfl

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

/-! ### 1. Soundness of `padGrad174` and `extractNonpivotJets174` -/

lemma padGrad174_length (n : Nat) (g : List I174) :
    (padGrad174 n g).length = n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    cases g with
    | nil => simp [padGrad174, ih]
    | cons x xs => simp [padGrad174, ih]

lemma padGrad174_getElem (n : Nat) (g : List I174) (k : Fin n) :
    (padGrad174 n g)[k.val]?.getD iZero = gradEntry g k.val := by
  rcases k with ⟨kv, hk⟩
  induction n generalizing g kv with
  | zero => omega
  | succ n ih =>
    cases g with
    | nil =>
      cases kv with
      | zero => simp [padGrad174, gradEntry]
      | succ kv =>
        have hlt : kv < n := by omega
        simpa [padGrad174, gradEntry] using ih [] kv hlt
    | cons x xs =>
      cases kv with
      | zero => simp [padGrad174, gradEntry]
      | succ kv =>
        have hlt : kv < n := by omega
        simpa [padGrad174, gradEntry] using ih xs kv hlt

def extractNonpivotReal {n : ℕ} (r : Nat) (WJ : List (Nat × List Jet174)) :
    Nat → PJet n → List (Nat × (VecN n → ℝ))
  | _, [] => []
  | idx, φ :: φs =>
    let tail := extractNonpivotReal r WJ (idx + 1) φs
    if 1 ≤ idx && idx < r && !(memPivots idx WJ) then
      (idx, φ) :: tail
    else
      tail

structure NonpivRel (n : ℕ) (jp : I174 × List I174) (rp : Nat × (VecN n → ℝ)) : Prop where
  grad_len : jp.2.length = n
  an : ∀ u : VecN n, AnalyticAt ℝ rp.2 u
  cMem : jp.1.Mem (rp.2 0)
  gMem : ∀ u ∈ Box72 n, ∀ k : Fin n,
    (jp.2[k.val]?.getD iZero).Mem (fderiv ℝ rp.2 u (Pi.single k 1))

lemma extractNonpivot_rel {n : ℕ} (r : Nat) (WJ : List (Nat × List Jet174))
    (idx : Nat) {PJ : List Jet174} {PR : PJet n} (h : PValid n PJ PR) :
    List.Forall₂ (NonpivRel n)
      (extractNonpivotJets174.go r n WJ idx PJ)
      (extractNonpivotReal r WJ idx PR) := by
  induction h generalizing idx with
  | nil => exact .nil
  | @cons j φ js φs hj _ ih =>
    unfold extractNonpivotJets174.go extractNonpivotReal
    by_cases hcond : (1 ≤ idx && idx < r && !(memPivots idx WJ)) = true
    · simp only [hcond, ↓reduceIte]
      refine .cons ?_ (ih (idx + 1))
      refine ⟨padGrad174_length n j.bGrad, hj.an, hj.cMem, ?_⟩
      intro u hu k
      rw [padGrad174_getElem n j.bGrad k]
      exact hj.gMem u hu k
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih (idx + 1)

lemma extractNonpivotReal_mem_props {n : ℕ} (r : Nat) (WJ : List (Nat × List Jet174))
    (idx : Nat) (PR : PJet n) :
    (∀ p ∈ extractNonpivotReal r WJ idx PR,
      idx ≤ p.1 ∧ 1 ≤ p.1 ∧ p.1 < r ∧ memPivots p.1 WJ = false ∧
      PR[p.1 - idx]?.getD (fun _ => 0) = p.2) ∧
    (∀ d : Nat, idx ≤ d → d < idx + PR.length →
      1 ≤ d → d < r → memPivots d WJ = false →
      ∃ φ, (d, φ) ∈ extractNonpivotReal r WJ idx PR) := by
  induction PR generalizing idx with
  | nil =>
    exact ⟨by simp [extractNonpivotReal], fun _ h1 h2 => absurd (by simpa using h2) (not_lt_of_ge h1)⟩
  | cons φ0 φs ih =>
    obtain ⟨ih1, ih2⟩ := ih (idx + 1)
    unfold extractNonpivotReal
    have hcond_iff : (1 ≤ idx && idx < r && !(memPivots idx WJ)) = true ↔
        (1 ≤ idx ∧ idx < r ∧ memPivots idx WJ = false) := by
      simp [Bool.and_eq_true, and_assoc]
    constructor
    · intro p hp
      by_cases hcond : (1 ≤ idx && idx < r && !(memPivots idx WJ)) = true
      · simp only [hcond, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hp_tail
        · obtain ⟨h1, h2, h3⟩ := hcond_iff.mp hcond
          refine ⟨le_rfl, h1, h2, h3, ?_⟩
          simp
        · obtain ⟨hge, h1, h2, h3, hget⟩ := ih1 p hp_tail
          refine ⟨by omega, h1, h2, h3, ?_⟩
          have hsub : p.1 - idx = (p.1 - (idx + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hget
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨hge, h1, h2, h3, hget⟩ := ih1 p hp
        refine ⟨by omega, h1, h2, h3, ?_⟩
        have hsub : p.1 - idx = (p.1 - (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
        exact hget
    · intro d hd_lo hd_hi hd1 hdr hmp
      by_cases heq : d = idx
      · subst heq
        have hcond : (1 ≤ d && d < r && !(memPivots d WJ)) = true :=
          hcond_iff.mpr ⟨hd1, hdr, hmp⟩
        simp only [hcond, ↓reduceIte]
        exact ⟨φ0, List.Mem.head _⟩
      · have hd_lo' : idx + 1 ≤ d := by omega
        have hd_hi' : d < (idx + 1) + φs.length := by simp at hd_hi; omega
        obtain ⟨φ, hmem⟩ := ih2 d hd_lo' hd_hi' hd1 hdr hmp
        by_cases hcond : (1 ≤ idx && idx < r && !(memPivots idx WJ)) = true
        · simp only [hcond, ↓reduceIte]
          exact ⟨φ, List.Mem.tail _ hmem⟩
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ⟨φ, hmem⟩

/-! ### 2. Soundness of `transposeInt`, `accumPrecond174`, and `checkStepAndDefect174` -/

def intAt (rows : List (List Int)) (i j : Nat) : Int :=
  (rows[i]?.getD [])[j]?.getD 0

lemma peelHeadsInt_spec {k : Nat} (rows : List (List Int))
    (hcols : ∀ row ∈ rows, row.length = k + 1) :
    ∃ col rest,
      peelHeadsInt rows = some (col, rest) ∧
      col.length = rows.length ∧
      rest.length = rows.length ∧
      (∀ r ∈ rest, r.length = k) ∧
      (∀ i < rows.length, col[i]?.getD 0 = intAt rows i 0 ∧
        ∀ j, intAt rest i j = intAt rows i (j + 1)) := by
  induction rows with
  | nil =>
    exact ⟨[], [], rfl, rfl, rfl, by simp, by simp⟩
  | cons row rs ih =>
    have hrow_len : row.length = k + 1 := hcols row (List.Mem.head _)
    cases row with
    | nil => simp at hrow_len
    | cons h t =>
      have ht_len : t.length = k := by simp at hrow_len; exact hrow_len
      obtain ⟨hs, ts, hpeel, hhs_len, hts_len, hts_cols, hidx⟩ :=
        ih (fun r hr => hcols r (List.Mem.tail _ hr))
      refine ⟨h :: hs, t :: ts, ?_, ?_, ?_, ?_, ?_⟩
      · simp [peelHeadsInt, hpeel]
      · simp [hhs_len]
      · simp [hts_len]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ht_len
        · exact hts_cols r hr'
      · intro i hi
        cases i with
        | zero =>
          simp [intAt]
        | succ i =>
          have hi' : i < rs.length := by simp at hi; exact hi
          simpa [intAt] using hidx i hi'

lemma transposeInt_spec (m : Nat) (rows : List (List Int))
    (hcols : ∀ row ∈ rows, row.length = m) :
    let cols := transposeInt m rows
    cols.length = m ∧
    (∀ col ∈ cols, col.length = rows.length) ∧
    (∀ p < m, ∀ i < rows.length, intAt cols p i = intAt rows i p) := by
  induction m generalizing rows with
  | zero =>
    simp [transposeInt]
  | succ m ih =>
    obtain ⟨col, rest, hpeel, hcol_len, hrest_len, hrest_cols, hidx⟩ :=
      peelHeadsInt_spec rows hcols
    obtain ⟨ih_len, ih_cols, ih_entry⟩ := ih rest hrest_cols
    have htr : transposeInt (m + 1) rows = col :: transposeInt m rest := by
      simp [transposeInt, hpeel]
    dsimp only
    rw [htr]
    refine ⟨by simp [ih_len], ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hcol_len
      · rw [← hrest_len]; exact ih_cols c hc'
    · intro p hp i hi
      cases p with
      | zero =>
        simpa [intAt] using (hidx i hi).1
      | succ p =>
        have hp' : p < m := by omega
        have hi' : i < rest.length := by omega
        calc
          intAt (col :: transposeInt m rest) (p + 1) i
              = intAt (transposeInt m rest) p i := by simp [intAt]
          _ = intAt rest i p := ih_entry p hp' i hi'
          _ = intAt rows i (p + 1) := (hidx i hi).2 p

private lemma zipWith_getElem_mem {α β γ : Type*} (fn : α → β → γ)
    (xs : List α) (ys : List β) (i : Nat) (hi : i < xs.length) (hy : xs.length = ys.length) :
    (xs.zipWith fn ys)[i]? = some (fn (xs[i]'hi) (ys[i]'(by omega))) := by
  simp [List.getElem?_zipWith, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < ys.length by omega)]

lemma accumPrecond174_sound (n : Nat)
    (bCols : List (List Int)) (fj : List (I174 × List I174))
    (hrel : List.Forall₂
      (fun (bCol : List Int) (pair : I174 × List I174) => bCol.length = n ∧ pair.2.length = n)
      bCols fj)
    (f0 : Nat → ℝ) (df : Nat → Fin n → ℝ)
    (hf0 : ∀ idx < fj.length, ((fj[idx]?).map Prod.fst).getD iZero |>.Mem (f0 idx))
    (hdf : ∀ idx < fj.length, ∀ k : Fin n,
      (((fj[idx]?).map Prod.snd).getD [])[k.val]?.getD iZero |>.Mem (df idx k))
    (stepAcc : List I174) (hstep_len : stepAcc.length = n)
    (sVal : Fin n → ℝ) (hsMem : ∀ i : Fin n, (stepAcc[i.val]?.getD iZero).Mem (sVal i))
    (prodAcc : List (List I174)) (hprod_len : prodAcc.length = n)
    (hprod_rows : ∀ row ∈ prodAcc, row.length = n)
    (pVal : Fin n → Fin n → ℝ)
    (hpMem : ∀ i k : Fin n, ((prodAcc[i.val]?.getD [])[k.val]?.getD iZero).Mem (pVal i k))
    {steps : List I174} {prods : List (List I174)}
    (hacc : accumPrecond174 n bCols fj stepAcc prodAcc = some (steps, prods)) :
    steps.length = n ∧
    prods.length = n ∧
    (∀ row ∈ prods, row.length = n) ∧
    (∀ i : Fin n, (steps[i.val]?.getD iZero).Mem
      (sVal i + ∑ idx : Fin bCols.length,
        ((intAt bCols idx.val i.val : ℝ) / S174R) * f0 idx.val)) ∧
    (∀ i k : Fin n, ((prods[i.val]?.getD [])[k.val]?.getD iZero).Mem
      (pVal i k + ∑ idx : Fin bCols.length,
        ((intAt bCols idx.val i.val : ℝ) / S174R) * df idx.val k)) := by
  induction hrel generalizing f0 df stepAcc sVal prodAcc pVal with
  | nil =>
    simp [accumPrecond174] at hacc
    rcases hacc with ⟨rfl, rfl⟩
    refine ⟨hstep_len, hprod_len, hprod_rows, ?_, ?_⟩
    · intro i; simpa using hsMem i
    · intro i k; simpa using hpMem i k
  | @cons bCol pair bRest fjRest hhead _ ih =>
    rcases pair with ⟨fRow, jRow⟩
    rcases hhead with ⟨hb_len, hj_len⟩
    dsimp only at hj_len
    unfold accumPrecond174 at hacc
    have hcond : (jRow.length == n && bCol.length == n) = true := by simp [hj_len, hb_len]
    simp only [hcond, ↓reduceIte] at hacc
    let stepAcc' := stepAcc.zipWith (fun acc bij => iPlus acc (iMul (iPoint bij) fRow)) bCol
    let prodAcc' := prodAcc.zipWith
      (fun accRow bij =>
        let bI := iPoint bij
        accRow.zipWith (fun acc a => iPlus acc (iMul bI a)) jRow)
      bCol
    have hstep'_len : stepAcc'.length = n := by simp [stepAcc', hstep_len, hb_len]
    have hprod'_len : prodAcc'.length = n := by simp [prodAcc', hprod_len, hb_len]
    have hprod'_rows : ∀ row ∈ prodAcc', row.length = n := by
      intro row hrow
      rw [List.mem_iff_getElem] at hrow
      rcases hrow with ⟨idx, hidx, rfl⟩
      have hi1 : idx < prodAcc.length := by omega
      have hget := zipWith_getElem_mem
        (fun accRow bij =>
          let bI := iPoint bij
          accRow.zipWith (fun acc a => iPlus acc (iMul bI a)) jRow)
        prodAcc bCol idx hi1 (by omega)
      have heq_row : prodAcc'[idx] =
          (prodAcc[idx]'hi1).zipWith (fun acc a => iPlus acc (iMul (iPoint (bCol[idx]'(by omega))) a)) jRow := by
        have h1 : prodAcc'[idx]? = some (prodAcc'[idx]'hidx) := List.getElem?_eq_getElem hidx
        exact Option.some.inj (h1.symm.trans hget)
      rw [heq_row]
      have hrlen : (prodAcc[idx]'hi1).length = n := hprod_rows _ (List.getElem_mem hi1)
      simp [hrlen, hj_len]
    let sVal' : Fin n → ℝ := fun i =>
      sVal i + ((bCol[i.val]?.getD 0 : ℝ) / S174R) * f0 0
    let pVal' : Fin n → Fin n → ℝ := fun i k =>
      pVal i k + ((bCol[i.val]?.getD 0 : ℝ) / S174R) * df 0 k
    have hf0_0 : fRow.Mem (f0 0) := by
      simpa using hf0 0 (by simp)
    have hdf_0 : ∀ k : Fin n, (jRow[k.val]?.getD iZero).Mem (df 0 k) := by
      intro k; simpa using hdf 0 (by simp) k
    have hsMem' : ∀ i : Fin n, (stepAcc'[i.val]?.getD iZero).Mem (sVal' i) := by
      intro i
      have hi1 : i.val < stepAcc.length := by omega
      have hi2 : i.val < bCol.length := by omega
      have hget := zipWith_getElem_mem
        (fun acc bij => iPlus acc (iMul (iPoint bij) fRow))
        stepAcc bCol i.val hi1 (by omega)
      rw [hget, Option.getD_some]
      have hm_acc : (stepAcc[i.val]'hi1).Mem (sVal i) := by
        simpa [List.getElem?_eq_getElem hi1] using hsMem i
      have hm_b : (iPoint (bCol[i.val]'hi2)).Mem (((bCol[i.val]'hi2 : Int) : ℝ) / S174R) :=
        iPoint_mem _
      have hb_eq : (bCol[i.val]?.getD 0 : Int) = bCol[i.val]'hi2 := by
        simp [List.getElem?_eq_getElem hi2]
      dsimp [sVal']
      rw [hb_eq]
      exact iPlus_mem hm_acc (iMul_mem hm_b hf0_0)
    have hpMem' : ∀ i k : Fin n, ((prodAcc'[i.val]?.getD [])[k.val]?.getD iZero).Mem (pVal' i k) := by
      intro i k
      have hi1 : i.val < prodAcc.length := by omega
      have hi2 : i.val < bCol.length := by omega
      have hget1 := zipWith_getElem_mem
        (fun accRow bij =>
          let bI := iPoint bij
          accRow.zipWith (fun acc a => iPlus acc (iMul bI a)) jRow)
        prodAcc bCol i.val hi1 (by omega)
      rw [hget1, Option.getD_some]
      have hrlen : (prodAcc[i.val]'hi1).length = n := hprod_rows _ (List.getElem_mem hi1)
      have hk1 : k.val < (prodAcc[i.val]'hi1).length := by omega
      have hk2 : k.val < jRow.length := by omega
      have hget2 := zipWith_getElem_mem
        (fun acc a => iPlus acc (iMul (iPoint (bCol[i.val]'hi2)) a))
        (prodAcc[i.val]'hi1) jRow k.val hk1 (by omega)
      rw [hget2, Option.getD_some]
      have hm_acc : ((prodAcc[i.val]'hi1)[k.val]'hk1).Mem (pVal i k) := by
        simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hk1] using hpMem i k
      have hm_b : (iPoint (bCol[i.val]'hi2)).Mem (((bCol[i.val]'hi2 : Int) : ℝ) / S174R) :=
        iPoint_mem _
      have hm_j : (jRow[k.val]'hk2).Mem (df 0 k) := by
        simpa [List.getElem?_eq_getElem hk2] using hdf_0 k
      have hb_eq : (bCol[i.val]?.getD 0 : Int) = bCol[i.val]'hi2 := by
        simp [List.getElem?_eq_getElem hi2]
      dsimp [pVal']
      rw [hb_eq]
      exact iPlus_mem hm_acc (iMul_mem hm_b hm_j)
    obtain ⟨hs_len, hp_len, hp_rows, hs_end, hp_end⟩ :=
      ih (fun idx => f0 (idx + 1)) (fun idx => df (idx + 1))
        (fun idx hidx => by simpa using hf0 (idx + 1) (by simp; omega))
        (fun idx hidx k => by simpa using hdf (idx + 1) (by simp; omega) k)
        stepAcc' hstep'_len sVal' hsMem'
        prodAcc' hprod'_len hprod'_rows pVal' hpMem' hacc
    refine ⟨hs_len, hp_len, hp_rows, ?_, ?_⟩
    · intro i
      have hsum : sVal i + ∑ idx : Fin (bCol :: bRest).length,
            ((intAt (bCol :: bRest) idx.val i.val : ℝ) / S174R) * f0 idx.val =
          sVal' i + ∑ idx : Fin bRest.length,
            ((intAt bRest idx.val i.val : ℝ) / S174R) * f0 (idx.val + 1) := by
        have h1 : (∑ idx : Fin (bCol :: bRest).length,
            ((intAt (bCol :: bRest) idx.val i.val : ℝ) / S174R) * f0 idx.val) =
          ((bCol[i.val]?.getD 0 : ℝ) / S174R) * f0 0 +
            ∑ idx : Fin bRest.length,
              ((intAt bRest idx.val i.val : ℝ) / S174R) * f0 (idx.val + 1) := by
          let g : Fin (bRest.length + 1) → ℝ := fun idx =>
            ((intAt (bCol :: bRest) idx.val i.val : ℝ) / S174R) * f0 idx.val
          change (∑ idx : Fin (bRest.length + 1), g idx) = _
          rw [Fin.sum_univ_succ]
          dsimp [g, intAt]
          rfl
        rw [h1]
        dsimp [sVal']
        ring
      rw [hsum]
      exact hs_end i
    · intro i k
      have hsum : pVal i k + ∑ idx : Fin (bCol :: bRest).length,
            ((intAt (bCol :: bRest) idx.val i.val : ℝ) / S174R) * df idx.val k =
          pVal' i k + ∑ idx : Fin bRest.length,
            ((intAt bRest idx.val i.val : ℝ) / S174R) * df (idx.val + 1) k := by
        have h1 : (∑ idx : Fin (bCol :: bRest).length,
            ((intAt (bCol :: bRest) idx.val i.val : ℝ) / S174R) * df idx.val k) =
          ((bCol[i.val]?.getD 0 : ℝ) / S174R) * df 0 k +
            ∑ idx : Fin bRest.length,
              ((intAt bRest idx.val i.val : ℝ) / S174R) * df (idx.val + 1) k := by
          let g : Fin (bRest.length + 1) → ℝ := fun idx =>
            ((intAt (bCol :: bRest) idx.val i.val : ℝ) / S174R) * df idx.val k
          change (∑ idx : Fin (bRest.length + 1), g idx) = _
          rw [Fin.sum_univ_succ]
          dsimp [g, intAt]
          rfl
        rw [h1]
        dsimp [pVal']
        ring
      rw [hsum]
      exact hp_end i k

lemma rowGap174_eq (rowIdx colIdx : Nat) (es : List I174) (acc : Int) :
    checkStepAndDefect174.rowGap rowIdx colIdx es acc =
      acc + ∑ idx : Fin es.length,
        iMag (iSub (if rowIdx == colIdx + idx.val then iOne else iZero) (es[idx])) := by
  induction es generalizing colIdx acc with
  | nil =>
    simp [checkStepAndDefect174.rowGap]
  | cons entry rest ih =>
    unfold checkStepAndDefect174.rowGap
    rw [ih (colIdx + 1)]
    let g : Fin (rest.length + 1) → Int := fun idx =>
      iMag (iSub (if rowIdx == colIdx + idx.val then iOne else iZero) ((entry :: rest)[idx.val]'idx.isLt))
    change _ = acc + ∑ idx : Fin (rest.length + 1), g idx
    rw [Fin.sum_univ_succ]
    have h0 : g 0 = iMag (iSub (if rowIdx == colIdx then iOne else iZero) entry) := by
      simp [g]
    have htail : (∑ idx : Fin rest.length,
        iMag (iSub (if rowIdx == (colIdx + 1) + idx.val then iOne else iZero) (rest[idx]))) =
      ∑ idx : Fin rest.length, g idx.succ := by
      refine Finset.sum_congr rfl fun idx _ => ?_
      dsimp [g]
      have hadd : (colIdx + 1) + idx.val = colIdx + (idx.val + 1) := by omega
      simp [hadd]
    rw [h0, htail]
    omega

lemma checkStepAndDefect174_sound (rowIdx : Nat) (steps : List I174) (prods : List (List I174))
    (h : checkStepAndDefect174 rowIdx steps prods = true) :
    steps.length = prods.length ∧
    ∀ off < steps.length,
      4 * iMag (steps[off]?.getD iZero) < RAD102 ∧
      let pRow := prods[off]?.getD []
      4 * (∑ k : Fin pRow.length,
        iMag (iSub (if (rowIdx + off) == k.val then iOne else iZero) (pRow[k]))) < S174 := by
  induction steps generalizing rowIdx prods with
  | nil =>
    cases prods with
    | nil => simp
    | cons _ _ => simp [checkStepAndDefect174] at h
  | cons s ss ih =>
    cases prods with
    | nil => simp [checkStepAndDefect174] at h
    | cons pRow pRows =>
      unfold checkStepAndDefect174 at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hstep, hgap⟩, hrest⟩
      obtain ⟨hlen, htail⟩ := ih (rowIdx + 1) pRows hrest
      refine ⟨by simp [hlen], ?_⟩
      intro off hoff
      cases off with
      | zero =>
        simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some]
        refine ⟨hstep, ?_⟩
        rw [rowGap174_eq rowIdx 0 pRow 0] at hgap
        simpa using hgap
      | succ off =>
        have hoff' : off < ss.length := by simp at hoff; exact hoff
        have h1 := htail off hoff'
        have hr : (rowIdx + 1) + off = rowIdx + (off + 1) := by omega
        rw [hr] at h1
        simpa using h1

/-! ### 3. Additional Helpers on `runForward174` and `memPivots` -/

lemma runForward174_length (word : List (Nat × Nat)) (paramsJ : List Jet174)
    {WJ : List (Nat × List Jet174)} {topJ : List Jet174}
    (hrun : runForward174 word paramsJ = some (WJ, topJ)) :
    WJ.length = word.length + 1 := by
  suffices hloop : ∀ (gs : List (Nat × Nat)) (curWJ : List (Nat × List Jet174)) (remJ : List Jet174),
      runForward174.loop gs curWJ remJ = some (WJ, topJ) →
      WJ.length = curWJ.length + gs.length by
    have h1 := hloop word [(1, [j174Zero, j174One])] paramsJ hrun
    rw [List.length_singleton] at h1
    omega
  intro gs
  induction gs with
  | nil =>
    intro curWJ remJ hloop
    unfold runForward174.loop at hloop
    by_cases hempty : remJ.isEmpty = true
    · simp only [hempty, ↓reduceIte] at hloop
      cases hlast : curWJ.getLast? with
      | none => simp [hlast] at hloop
      | some p =>
        simp only [hlast, Option.some.injEq, Prod.mk.injEq] at hloop
        rcases hloop with ⟨rfl, _⟩
        simp
    · simp [hempty] at hloop
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    intro curWJ remJ hloop
    unfold runForward174.loop at hloop
    by_cases hle : a + b ≤ maxPivotDeg curWJ
    · simp [hle] at hloop
    · simp only [hle, ↓reduceIte] at hloop
      cases ha : lookupBasis174 curWJ a with
      | none => simp [ha] at hloop
      | some Wa =>
        cases hb : lookupBasis174 curWJ b with
        | none => simp [ha, hb] at hloop
        | some Wb =>
          simp only [ha, hb] at hloop
          cases hF : buildLin174 a curWJ Wa remJ with
          | none => simp [hF] at hloop
          | some pF =>
            rcases pF with ⟨FJ, rem1⟩
            simp only [hF] at hloop
            cases hG : buildLin174 b curWJ Wb rem1 with
            | none => simp [hG] at hloop
            | some pG =>
              rcases pG with ⟨GJ, rem2⟩
              simp only [hG] at hloop
              have hrec := ih (curWJ ++ [(a + b, reducePivots174 (p174Mul FJ GJ) curWJ.reverse)]) rem2 hloop
              simp at hrec ⊢
              omega

lemma memPivots_iff_exists {n : ℕ} {WJ : List (Nat × List Jet174)} {WR : List (Nat × PJet n)}
    (hrel : List.Forall₂ (fun pj pr => pj.1 = pr.1 ∧ PValid n pj.2 pr.2) WJ WR) (k : Nat) :
    memPivots k WJ = true ↔ ∃ p ∈ WR, p.1 = k := by
  induction hrel with
  | nil => simp [memPivots]
  | @cons pj pr restJ restR hpj _ ih =>
    rcases pj with ⟨dJ, _⟩
    rcases pr with ⟨dR, pR⟩
    rcases hpj with ⟨rfl, _⟩
    simp only [memPivots, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    constructor
    · rintro (h1 | ⟨p, hp, rfl⟩)
      · exact ⟨(dJ, pR), Or.inl rfl, h1.symm⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    · rintro ⟨p, rfl | hp, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p, hp, rfl⟩

lemma pValid_coeff_analytic {n : ℕ} {PJ : List Jet174} {PR : PJet n}
    (h : PValid n PJ PR) (k : ℕ) (u : VecN n) :
    AnalyticAt ℝ (fun v : VecN n => (evalPoly PR v).coeff k) u := by
  suffices hget : AnalyticAt ℝ (PR[k]?.getD (fun _ => 0)) u by
    have hfun : (fun v : VecN n => (evalPoly PR v).coeff k) = PR[k]?.getD (fun _ => 0) := by
      funext v
      exact evalPoly_coeff PR v k
    rwa [hfun]
  induction h generalizing k with
  | nil =>
    simp only [List.getElem?_nil, Option.getD_none]
    exact analyticAt_const
  | @cons j φ js φs hj _ ih =>
    cases k with
    | zero =>
      simpa using hj.an u
    | succ k =>
      simpa using ih k

/-! ### 4. Standalone Full-Readout Theorem from a Regular Nonpivot Zero -/

abbrev FullParam (m n : ℕ) := ℝ × (Fin m → ℝ) × VecN n × ℝ

private lemma finrank_fullParam (m n r : ℕ) (hdim : n + m + 1 = r) :
    Module.finrank ℝ (FullParam m n) = Module.finrank ℝ (VecN (r + 1)) := by
  simp only [FullParam, VecN, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  omega

/-- Given a well-formed `(m + 1)`-register bank `WR` reaching top degree `r = n + m + 1` and a
regular zero `uStar : VecN n` of the `n` nonpivot coefficients `Φ` of `topR`, the full `(r + 1)`
readout is a local real-analytic diffeomorphism onto a neighborhood of `X ^ r`, yielding
`Spectra.Universal m r` via `exact_coverage_of_local_monomial`. -/
theorem universal_of_bank_regular_zero {m n r : ℕ}
    (hdim : n + m + 1 = r)
    (E : VecN n → Space ℝ)
    (WJ : List (Nat × List Jet174)) (WR : List (Nat × PJet n))
    (topJ : List Jet174) (topR : PJet n)
    (hwf : BankWF n E WJ WR)
    (hone : ∀ u : VecN n, (1 : ℝ[X]) ∈ E u)
    (hcomp : ∀ u : VecN n, ∀ q ∈ E u, Computes (inputs ℝ) m q)
    (hWR_len : WR.length = m + 1)
    (hlastR : WR.getLast? = some (r, topR))
    (htopV : PValid n topJ topR)
    (nonpivDeg : Fin n → ℕ)
    (hnp_bounds : ∀ p : Fin n, 1 ≤ nonpivDeg p ∧ nonpivDeg p < r)
    (hnp_cover_deg : ∀ k : ℕ, 1 ≤ k → k < r → memPivots k WJ = false → ∃ p : Fin n, nonpivDeg p = k)
    (Φ : VecN n → VecN n)
    (hΦ_an_comp : ∀ (p : Fin n) (u : VecN n), AnalyticAt ℝ (fun v => Φ v p) u)
    (hΦ_coeff : ∀ (u : VecN n) (p : Fin n), Φ u p = (evalPoly topR u).coeff (nonpivDeg p))
    (uStar : VecN n)
    (hΦ_uStar : Φ uStar = 0)
    (hΦ_bij : Function.Bijective (fderiv ℝ Φ uStar)) :
    Spectra.Universal m r := by
  have hr_pos : 0 < r := by omega
  have htop_mem : (r, topR) ∈ WR := List.mem_of_getLast? hlastR
  have htopR_len : topR.length = r + 1 := hwf.len_eq _ htop_mem
  have hΦ_fderiv_apply : ∀ (u v : VecN n) (p : Fin n),
      (fderiv ℝ Φ u v) p = fderiv ℝ (fun w => Φ w p) u v := by
    intro u v p
    have hd : HasFDerivAt Φ (ContinuousLinearMap.pi fun q => fderiv ℝ (fun w => Φ w q) u) u :=
      hasFDerivAt_pi.mpr fun q => (hΦ_an_comp q u).differentiableAt.hasFDerivAt
    rw [hd.fderiv]
    rfl
  -- Decompose `WR = oldWR ++ [(r, topR)]`
  let oldWR := WR.dropLast
  have hne_WR : WR ≠ [] := hwf.nonempty
  have hlast_get : WR.getLast hne_WR = (r, topR) :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne_WR).symm.trans hlastR)
  have hWR_split : WR = oldWR ++ [(r, topR)] := by
    simpa [oldWR, hlast_get] using (List.dropLast_append_getLast hne_WR).symm
  have holdWR_len : oldWR.length = m := by
    dsimp [oldWR]
    rw [List.length_dropLast, hWR_len]
    omega
  have hold_mem : ∀ t : Fin m, oldWR[t.val]'(by omega) ∈ WR := by
    intro t
    exact List.dropLast_subset _ (List.getElem_mem _)
  have hold_lt : ∀ t : Fin m, (oldWR[t.val]'(by omega)).1 < r := by
    intro t
    have hm : oldWR[t.val]'(by omega) ∈ oldWR := List.getElem_mem _
    have hpw := hwf.pairwise_lt
    rw [hWR_split, List.pairwise_append] at hpw
    exact hpw.2.2 _ hm (r, topR) (List.Mem.head _)
  have hold_inj : ∀ s t : Fin m,
      (oldWR[s.val]'(by omega)).1 = (oldWR[t.val]'(by omega)).1 → s = t := by
    intro s t heq
    have hpw := hwf.pairwise_lt
    rw [hWR_split, List.pairwise_append] at hpw
    rcases lt_trichotomy s.val t.val with hlt | hval | hgt
    · exfalso
      have h1 := List.pairwise_iff_getElem.mp hpw.1 s.val t.val (by omega) (by omega) hlt
      omega
    · exact Fin.ext hval
    · exfalso
      have h1 := List.pairwise_iff_getElem.mp hpw.1 t.val s.val (by omega) (by omega) hgt
      omega
  have htop_uStar_coeff : ∀ k : ℕ, k ≤ r →
      (evalPoly topR uStar).coeff k = if k = r then 1 else 0 := by
    intro k hk_le
    by_cases hk0 : k = 0
    · subst hk0
      have hne : (0 : ℕ) ≠ r := by omega
      simp only [hne, ↓reduceIte]
      exact hwf.coeff_zero _ htop_mem uStar
    · by_cases hkr : k = r
      · subst hkr
        simp only [↓reduceIte]
        simpa using hwf.coeff_piv _ htop_mem _ htop_mem uStar
      · simp only [hkr, ↓reduceIte]
        have hk1 : 1 ≤ k := by omega
        have hkl : k < r := by omega
        by_cases hmp : memPivots k WJ = true
        · obtain ⟨p, hp_mem, rfl⟩ := (memPivots_iff_exists hwf.rel k).mp hmp
          have hne : r ≠ p.1 := by omega
          simpa [hne] using hwf.coeff_piv _ htop_mem p hp_mem uStar
        · have hmp_f : memPivots k WJ = false := Bool.eq_false_iff.mpr hmp
          obtain ⟨pFin, hpdeg⟩ := hnp_cover_deg k hk1 hkl hmp_f
          rw [← hpdeg, ← hΦ_coeff uStar pFin]
          exact congrFun hΦ_uStar pFin
  let P_full : FullParam m n → ℝ[X] := fun x =>
    Polynomial.C x.1 +
      (∑ t : Fin m, Polynomial.C (x.2.1 t) * evalPoly (oldWR[t.val]'(by omega)).2 x.2.2.1) +
      Polynomial.C x.2.2.2 * evalPoly topR x.2.2.1
  let F_full : FullParam m n → VecN (r + 1) :=
    fun x k => (P_full x).coeff k.val
  have hP_full_deg : ∀ x : FullParam m n, (P_full x).natDegree ≤ r := by
    intro x
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    change ((Polynomial.C x.1 +
        (∑ t : Fin m, Polynomial.C (x.2.1 t) * evalPoly (oldWR[t.val]'(by omega)).2 x.2.2.1)) +
        Polynomial.C x.2.2.2 * evalPoly topR x.2.2.1).coeff N = 0
    rw [Polynomial.coeff_add, Polynomial.coeff_add, poly_sum_coeff, Polynomial.coeff_C_mul]
    have hc0 : (Polynomial.C x.1).coeff N = 0 := by rw [Polynomial.coeff_C]; simp [show N ≠ 0 by omega]
    have hcold : ∑ t : Fin m,
        (Polynomial.C (x.2.1 t) * evalPoly (oldWR[t.val]'(by omega)).2 x.2.2.1).coeff N = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Polynomial.coeff_C_mul]
      have hlen_t := hwf.len_eq _ (hold_mem t)
      have hlt_t := hold_lt t
      have hz : (evalPoly (oldWR[t.val]'(by omega)).2 x.2.2.1).coeff N = 0 := by
        rw [evalPoly_coeff, List.getElem?_eq_none (by omega)]
        rfl
      rw [hz, mul_zero]
    have hctop : (evalPoly topR x.2.2.1).coeff N = 0 := by
      rw [evalPoly_coeff, List.getElem?_eq_none (by omega)]
      rfl
    rw [hc0, hcold, hctop, mul_zero, add_zero, add_zero]
  have hP_full_comp : ∀ x : FullParam m n, Computes (inputs ℝ) m (P_full x) := by
    intro x
    apply hcomp x.2.2.1
    dsimp [P_full]
    refine (E x.2.2.1).add_mem ((E x.2.2.1).add_mem ?_ ?_) ?_
    · have h1 : Polynomial.C x.1 = x.1 • (1 : ℝ[X]) := by
        rw [Polynomial.smul_eq_C_mul, mul_one]
      rw [h1]
      exact (E x.2.2.1).smul_mem x.1 (hone x.2.2.1)
    · refine Submodule.sum_mem (E x.2.2.1) fun t _ => ?_
      rw [← Polynomial.smul_eq_C_mul]
      exact (E x.2.2.1).smul_mem (x.2.1 t) (hwf.held _ (hold_mem t) x.2.2.1)
    · rw [← Polynomial.smul_eq_C_mul]
      exact (E x.2.2.1).smul_mem x.2.2.2 (hwf.held _ htop_mem x.2.2.1)
  let xStar : FullParam m n := (0, 0, uStar, 1)
  have hF_full_xStar : ∀ k : Fin (r + 1),
      F_full xStar k = (Polynomial.X ^ r : ℝ[X]).coeff k.val := by
    intro k
    have hP_xStar : P_full xStar = evalPoly topR uStar := by
      dsimp [P_full, xStar]
      simp
    dsimp [F_full]
    rw [hP_xStar, htop_uStar_coeff k.val (by omega), Polynomial.coeff_X_pow]
  let projC0 : FullParam m n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let projRest1 : FullParam m n →L[ℝ] (Fin m → ℝ) × VecN n × ℝ :=
    ContinuousLinearMap.snd ℝ ℝ _
  let projCOld (t : Fin m) : FullParam m n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj t).comp
      ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) _).comp projRest1)
  let projRest2 : FullParam m n →L[ℝ] VecN n × ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) _).comp projRest1
  let projU : FullParam m n →L[ℝ] VecN n :=
    (ContinuousLinearMap.fst ℝ (VecN n) ℝ).comp projRest2
  let projCr : FullParam m n →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (VecN n) ℝ).comp projRest2
  have hold_pvalid : ∀ t : Fin m, ∃ PJ : List Jet174,
      PValid n PJ (oldWR[t.val]'(by omega)).2 := by
    intro t
    have hm : oldWR[t.val]'(by omega) ∈ WR := hold_mem t
    rw [List.mem_iff_getElem] at hm
    rcases hm with ⟨idx, hidx, heq⟩
    have hidxJ : idx < WJ.length := by rw [hwf.rel.length_eq]; exact hidx
    have hpair := (List.forall₂_iff_get.mp hwf.rel).2 idx hidxJ hidx
    simp only [List.get_eq_getElem] at hpair
    rw [heq] at hpair
    exact ⟨(WJ[idx]'hidxJ).2, hpair.2⟩
  have hF_full_row_eq : ∀ (k : Fin (r + 1)) (x : FullParam m n),
      F_full x k =
        (if k.val = 0 then projC0 x else 0) +
        (∑ t : Fin m, projCOld t x *
          (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val) +
        projCr x * (evalPoly topR (projU x)).coeff k.val := by
    intro k x
    change ((Polynomial.C x.1 +
        (∑ t : Fin m, Polynomial.C (x.2.1 t) * evalPoly (oldWR[t.val]'(by omega)).2 x.2.2.1)) +
        Polynomial.C x.2.2.2 * evalPoly topR x.2.2.1).coeff k.val =
      (if k.val = 0 then x.1 else 0) +
      (∑ t : Fin m, x.2.1 t * (evalPoly (oldWR[t.val]'(by omega)).2 x.2.2.1).coeff k.val) +
      x.2.2.2 * (evalPoly topR x.2.2.1).coeff k.val
    rw [Polynomial.coeff_add, Polynomial.coeff_add, poly_sum_coeff,
        Polynomial.coeff_C, Polynomial.coeff_C_mul]
    have hsum_eq : (∑ t : Fin m,
          (Polynomial.C (x.2.1 t) * evalPoly (oldWR[t.val]'(by omega)).2 x.2.2.1).coeff k.val) =
        ∑ t : Fin m, x.2.1 t * (evalPoly (oldWR[t.val]'(by omega)).2 x.2.2.1).coeff k.val :=
      Finset.sum_congr rfl fun t _ => Polynomial.coeff_C_mul _
    rw [hsum_eq]
  have hF_full_an : AnalyticAt ℝ F_full xStar := by
    apply analyticAt_vecN
    intro k
    have hfun : (fun x : FullParam m n => F_full x k) =
        fun x => (if k.val = 0 then projC0 x else 0) +
          (∑ t : Fin m, projCOld t x *
            (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val) +
          projCr x * (evalPoly topR (projU x)).coeff k.val := by
      funext x; exact hF_full_row_eq k x
    rw [hfun]
    have han1 : AnalyticAt ℝ (fun x : FullParam m n => if k.val = 0 then projC0 x else 0) xStar := by
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]; exact projC0.analyticAt xStar
      · simp only [hk0, ↓reduceIte]; exact analyticAt_const
    have han2 : AnalyticAt ℝ (fun x : FullParam m n =>
        ∑ t : Fin m, projCOld t x *
          (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val) xStar := by
      suffices hsum_an : ∀ s : Finset (Fin m), AnalyticAt ℝ (fun x : FullParam m n =>
          ∑ t ∈ s, projCOld t x *
            (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val) xStar from
        hsum_an Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | @insert t s ht ih =>
        have hfn_eq : (fun x : FullParam m n =>
            ∑ t' ∈ insert t s, projCOld t' x *
              (evalPoly (oldWR[t'.val]'(by omega)).2 (projU x)).coeff k.val) =
          fun x => projCOld t x *
              (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val +
            ∑ t' ∈ s, projCOld t' x *
              (evalPoly (oldWR[t'.val]'(by omega)).2 (projU x)).coeff k.val := by
          funext x; exact Finset.sum_insert ht
        rw [hfn_eq]
        obtain ⟨PJ_t, hPV_t⟩ := hold_pvalid t
        have hcomp_t : AnalyticAt ℝ
            ((fun u : VecN n => (evalPoly (oldWR[t.val]'(by omega)).2 u).coeff k.val) ∘ projU) xStar :=
          AnalyticAt.comp (pValid_coeff_analytic hPV_t k.val (projU xStar)) (projU.analyticAt xStar)
        exact ((projCOld t).analyticAt xStar |>.mul hcomp_t).add ih
    have hcomp_top : AnalyticAt ℝ
        ((fun u : VecN n => (evalPoly topR u).coeff k.val) ∘ projU) xStar :=
      AnalyticAt.comp (pValid_coeff_analytic htopV k.val (projU xStar)) (projU.analyticAt xStar)
    have han3 : AnalyticAt ℝ
        (fun x : FullParam m n => projCr x * (evalPoly topR (projU x)).coeff k.val) xStar :=
      (projCr.analyticAt xStar).mul hcomp_top
    exact (han1.add han2).add han3
  have hfderiv_row : ∀ (dx : FullParam m n) (k : Fin (r + 1)),
      (fderiv ℝ F_full xStar dx) k =
        (if k.val = 0 then dx.1 else 0) +
        (∑ t : Fin m, dx.2.1 t * (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff k.val) +
        (dx.2.2.2 * (evalPoly topR uStar).coeff k.val +
          fderiv ℝ (fun u => (evalPoly topR u).coeff k.val) uStar dx.2.2.1) := by
    intro dx k
    let L1 : FullParam m n →L[ℝ] ℝ := if k.val = 0 then projC0 else 0
    let L2 : FullParam m n →L[ℝ] ℝ :=
      ∑ t : Fin m, (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff k.val • projCOld t
    let L3 : FullParam m n →L[ℝ] ℝ :=
      ((fderiv ℝ (fun u => (evalPoly topR u).coeff k.val) uStar).comp projU) +
        (evalPoly topR uStar).coeff k.val • projCr
    have hrow_hd : HasFDerivAt (fun x : FullParam m n => F_full x k) ((L1 + L2) + L3) xStar := by
      have hfun : (fun x : FullParam m n => F_full x k) =
          fun x => (if k.val = 0 then projC0 x else 0) +
            (∑ t : Fin m, projCOld t x *
              (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val) +
            projCr x * (evalPoly topR (projU x)).coeff k.val := by
        funext x; exact hF_full_row_eq k x
      rw [hfun]
      have hd1 : HasFDerivAt (fun x : FullParam m n => if k.val = 0 then projC0 x else 0) L1 xStar := by
        dsimp [L1]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte]; exact projC0.hasFDerivAt
        · simp only [hk0, ↓reduceIte]; exact hasFDerivAt_const 0 xStar
      have hd2 : HasFDerivAt (fun x : FullParam m n =>
          ∑ t : Fin m, projCOld t x *
            (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val) L2 xStar := by
        dsimp [L2]
        suffices hsum_hd : ∀ s : Finset (Fin m), HasFDerivAt (fun x : FullParam m n =>
            ∑ t ∈ s, projCOld t x *
              (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val)
            (∑ t ∈ s, (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff k.val • projCOld t)
            xStar from hsum_hd Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hasFDerivAt_const (0 : ℝ) xStar
        | @insert t s ht ih =>
          have hfn_eq : (fun x : FullParam m n =>
              ∑ t' ∈ insert t s, projCOld t' x *
                (evalPoly (oldWR[t'.val]'(by omega)).2 (projU x)).coeff k.val) =
            fun x => projCOld t x *
                (evalPoly (oldWR[t.val]'(by omega)).2 (projU x)).coeff k.val +
              ∑ t' ∈ s, projCOld t' x *
                (evalPoly (oldWR[t'.val]'(by omega)).2 (projU x)).coeff k.val := by
            funext x; exact Finset.sum_insert ht
          rw [hfn_eq, Finset.sum_insert ht]
          obtain ⟨PJ_t, hPV_t⟩ := hold_pvalid t
          have hwt_hd : HasFDerivAt
              ((fun u : VecN n => (evalPoly (oldWR[t.val]'(by omega)).2 u).coeff k.val) ∘ projU)
              ((fderiv ℝ (fun u => (evalPoly (oldWR[t.val]'(by omega)).2 u).coeff k.val) uStar).comp projU)
              xStar :=
            HasFDerivAt.comp xStar
              ((pValid_coeff_analytic hPV_t k.val uStar).differentiableAt.hasFDerivAt)
              projU.hasFDerivAt
          have hmul_hd := ((projCOld t).hasFDerivAt (x := xStar)).mul hwt_hd
          have hzero_c : projCOld t xStar = 0 := rfl
          have hu_eq : ((fun u : VecN n => (evalPoly (oldWR[t.val]'(by omega)).2 u).coeff k.val) ∘ projU) xStar =
              (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff k.val := rfl
          rw [hzero_c, hu_eq, zero_smul, zero_add] at hmul_hd
          exact hmul_hd.add ih
      have htop_hd : HasFDerivAt
          ((fun u : VecN n => (evalPoly topR u).coeff k.val) ∘ projU)
          ((fderiv ℝ (fun u => (evalPoly topR u).coeff k.val) uStar).comp projU) xStar :=
        HasFDerivAt.comp xStar
          ((pValid_coeff_analytic htopV k.val uStar).differentiableAt.hasFDerivAt)
          projU.hasFDerivAt
      have hd3 : HasFDerivAt
          (fun x : FullParam m n => projCr x * (evalPoly topR (projU x)).coeff k.val) L3 xStar := by
        have hm := (projCr.hasFDerivAt (x := xStar)).mul htop_hd
        have hcr_one : projCr xStar = 1 := rfl
        have hu_eq : ((fun u : VecN n => (evalPoly topR u).coeff k.val) ∘ projU) xStar =
            (evalPoly topR uStar).coeff k.val := rfl
        rw [hcr_one, hu_eq, one_smul] at hm
        exact hm
      exact (hd1.add hd2).add hd3
    have hproj_hd : HasFDerivAt (fun x : FullParam m n => F_full x k)
        ((ContinuousLinearMap.proj k).comp (fderiv ℝ F_full xStar)) xStar := by
      exact HasFDerivAt.comp xStar (ContinuousLinearMap.proj k).hasFDerivAt
        hF_full_an.differentiableAt.hasFDerivAt
    have heq_clm : (ContinuousLinearMap.proj k).comp (fderiv ℝ F_full xStar) = (L1 + L2) + L3 :=
      hproj_hd.unique hrow_hd
    have happ := congrArg (fun L => L dx) heq_clm
    change (fderiv ℝ F_full xStar dx) k = L1 dx + L2 dx + L3 dx at happ
    rw [happ]
    have hL1 : L1 dx = if k.val = 0 then dx.1 else 0 := by
      dsimp [L1, projC0]
      by_cases hk0 : k.val = 0 <;> simp [hk0]
    have hL2 : L2 dx = ∑ t : Fin m, dx.2.1 t * (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff k.val := by
      have hclm_sum : ∀ s : Finset (Fin m),
          (∑ t ∈ s, (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff k.val • projCOld t) dx =
          ∑ t ∈ s, dx.2.1 t * (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff k.val := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert t s ht ih =>
          rw [Finset.sum_insert ht, Finset.sum_insert ht]
          change ((evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff k.val * dx.2.1 t) +
            (∑ t' ∈ s, (evalPoly (oldWR[t'.val]'(by omega)).2 uStar).coeff k.val • projCOld t') dx = _
          rw [ih]
          ring
      exact hclm_sum Finset.univ
    have hL3 : L3 dx = dx.2.2.2 * (evalPoly topR uStar).coeff k.val +
        fderiv ℝ (fun u => (evalPoly topR u).coeff k.val) uStar dx.2.2.1 := by
      change (fderiv ℝ (fun u => (evalPoly topR u).coeff k.val) uStar dx.2.2.1) +
          (evalPoly topR uStar).coeff k.val * dx.2.2.2 = _
      ring
    rw [hL1, hL2, hL3]
  -- Block-triangular injectivity -> bijectivity
  have hinj_full : Function.Injective (fderiv ℝ F_full xStar).toLinearMap := by
    suffices hker : ∀ dx : FullParam m n, fderiv ℝ F_full xStar dx = 0 → dx = 0 by
      intro x1 x2 hx
      have hsub : fderiv ℝ F_full xStar (x1 - x2) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hx
      exact sub_eq_zero.mp (hker (x1 - x2) hsub)
    intro dx hdx0
    rcases dx with ⟨dc0, dcOld, du, dcr⟩
    have hrow0 : ∀ k : Fin (r + 1), (fderiv ℝ F_full xStar (dc0, dcOld, du, dcr)) k = 0 :=
      fun k => congrFun hdx0 k
    have hdc0 : dc0 = 0 := by
      have h0 := hrow0 ⟨0, by omega⟩
      rw [hfderiv_row] at h0
      dsimp only at h0
      have hold0 : ∀ t : Fin m,
          (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff 0 = 0 :=
        fun t => hwf.coeff_zero _ (hold_mem t) uStar
      have htop0_fn : (fun u : VecN n => (evalPoly topR u).coeff 0) = fun _ => 0 := by
        funext u; exact hwf.coeff_zero _ htop_mem u
      have htop0_val : (evalPoly topR uStar).coeff 0 = 0 :=
        hwf.coeff_zero _ htop_mem uStar
      simp [hold0, htop0_fn, htop0_val] at h0
      exact h0
    have hdcr : dcr = 0 := by
      have hr := hrow0 ⟨r, by omega⟩
      rw [hfderiv_row] at hr
      dsimp only at hr
      have hr_ne0 : r ≠ 0 := by omega
      have hold_r : ∀ t : Fin m,
          (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff r = 0 := by
        intro t
        have hne : (oldWR[t.val]'(by omega)).1 ≠ r := ne_of_lt (hold_lt t)
        simpa [hne] using hwf.coeff_piv _ (hold_mem t) (r, topR) htop_mem uStar
      have htop_r_fn : (fun u : VecN n => (evalPoly topR u).coeff r) = fun _ => 1 := by
        funext u; simpa using hwf.coeff_piv _ htop_mem _ htop_mem u
      have htop_r_val : (evalPoly topR uStar).coeff r = 1 := by
        simpa using hwf.coeff_piv _ htop_mem _ htop_mem uStar
      simp [hr_ne0, hold_r, htop_r_fn, htop_r_val] at hr
      exact hr
    have hdcOld : dcOld = 0 := by
      ext s
      let ds := (oldWR[s.val]'(by omega)).1
      have hds_lt : ds < r := hold_lt s
      have hds_pos : 1 ≤ ds := hwf.pos _ (hold_mem s)
      have hs := hrow0 ⟨ds, by omega⟩
      rw [hfderiv_row] at hs
      dsimp only at hs
      have hds_ne0 : ds ≠ 0 := by omega
      have htop_ds_fn : (fun u : VecN n => (evalPoly topR u).coeff ds) = fun _ => 0 := by
        funext u
        have hne : r ≠ (oldWR[s.val]'(by omega)).1 := ne_of_gt hds_lt
        have h1 := hwf.coeff_piv _ htop_mem _ (hold_mem s) u
        simpa [ds, hne] using h1
      have htop_ds_val : (evalPoly topR uStar).coeff ds = 0 :=
        congrFun htop_ds_fn uStar
      have hdiag1 : (evalPoly (oldWR[s.val]'(by omega)).2 uStar).coeff ds = 1 := by
        simpa [ds] using hwf.coeff_piv _ (hold_mem s) _ (hold_mem s) uStar
      have hold_ds : ∑ t : Fin m,
          dcOld t * (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff ds = dcOld s := by
        calc
          ∑ t : Fin m, dcOld t * (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff ds
              = dcOld s * (evalPoly (oldWR[s.val]'(by omega)).2 uStar).coeff ds := by
                refine Finset.sum_eq_single s (fun t _ hts => ?_) (fun habs => absurd (Finset.mem_univ s) habs)
                have hne : (oldWR[t.val]'(by omega)).1 ≠ (oldWR[s.val]'(by omega)).1 :=
                  fun h => hts (hold_inj t s h)
                have h0 : (evalPoly (oldWR[t.val]'(by omega)).2 uStar).coeff ds = 0 := by
                  have h1 := hwf.coeff_piv _ (hold_mem t) _ (hold_mem s) uStar
                  simpa [ds, hne] using h1
                rw [h0, mul_zero]
          _ = dcOld s := by rw [hdiag1, mul_one]
      simp [hds_ne0, htop_ds_fn, htop_ds_val, hold_ds] at hs
      exact hs
    have hdu : du = 0 := by
      have hΦ_du : fderiv ℝ Φ uStar du = 0 := by
        ext p
        rw [Pi.zero_apply, hΦ_fderiv_apply uStar du p]
        obtain ⟨hdp_pos, hdp_lt⟩ := hnp_bounds p
        let dp := nonpivDeg p
        have hp_row := hrow0 ⟨dp, by omega⟩
        rw [hfderiv_row] at hp_row
        dsimp only at hp_row
        have hdp_ne0 : dp ≠ 0 := by omega
        have hΦ_fn : (fun u : VecN n => Φ u p) =
            fun u : VecN n => (evalPoly topR u).coeff dp := by
          funext u; exact hΦ_coeff u p
        rw [hΦ_fn]
        simp [hdp_ne0, hdcOld, hdcr] at hp_row
        exact hp_row
      have h0 : fderiv ℝ Φ uStar du = fderiv ℝ Φ uStar 0 := by
        rw [hΦ_du, map_zero]
      exact hΦ_bij.1 h0
    subst hdc0; subst hdcOld; subst hdu; subst hdcr
    rfl
  have hsurj_full : Function.Surjective (fderiv ℝ F_full xStar).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_fullParam m n r hdim)).mp hinj_full
  let L_equiv : FullParam m n ≃L[ℝ] VecN (r + 1) :=
    (LinearEquiv.ofBijective (fderiv ℝ F_full xStar).toLinearMap
      ⟨hinj_full, hsurj_full⟩).toContinuousLinearEquiv
  have hL_coe : (L_equiv : FullParam m n →L[ℝ] VecN (r + 1)) = fderiv ℝ F_full xStar :=
    ContinuousLinearMap.ext fun _ => rfl
  have hstrict_full : HasStrictFDerivAt F_full
      (L_equiv : FullParam m n →L[ℝ] VecN (r + 1)) xStar := by
    rw [hL_coe]
    exact hF_full_an.hasStrictFDerivAt
  let eFull := hstrict_full.toOpenPartialHomeomorph F_full
  have hmem_src : xStar ∈ eFull.source :=
    hstrict_full.mem_toOpenPartialHomeomorph_source
  have he_coe : (eFull : FullParam m n → VecN (r + 1)) = F_full :=
    hstrict_full.toOpenPartialHomeomorph_coe
  let yMon : VecN (r + 1) := F_full xStar
  have hmem_tgt : yMon ∈ eFull.target := by
    have h1 : eFull xStar = yMon := by rw [he_coe]
    rw [← h1]
    exact eFull.map_source hmem_src
  obtain ⟨δOpen, hδ_pos, hball_sub⟩ :=
    Metric.isOpen_iff.mp eFull.open_target yMon hmem_tgt
  let ε : ℝ := δOpen / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  intro p hp_deg
  have hp_ne : p ≠ 0 := by
    intro hp0; subst hp0; simp at hp_deg; omega
  apply exact_coverage_of_local_monomial hε_pos ?_ p hp_deg hp_ne
  intro q hq_deg hclose
  let vq : VecN (r + 1) := fun k => q.coeff k.val
  have hvq_ball : vq ∈ Metric.ball yMon δOpen := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_le : ‖vq - yMon‖ ≤ ε := by
      rw [pi_norm_le_iff_of_nonneg hε_pos.le]
      intro k
      change |q.coeff k.val - F_full xStar k| ≤ ε
      rw [hF_full_xStar k]
      exact hclose k.val (by omega)
    exact lt_of_le_of_lt hnorm_le (half_lt_self hδ_pos)
  have hvq_tgt : vq ∈ eFull.target := hball_sub hvq_ball
  let xq : FullParam m n := eFull.symm vq
  have hFxq : F_full xq = vq := by
    rw [← he_coe]
    exact eFull.right_inv hvq_tgt
  have hP_eq_q : P_full xq = q := by
    ext idx
    by_cases hle : idx ≤ r
    · exact congrFun hFxq ⟨idx, by omega⟩
    · have hgt : r < idx := by omega
      have h1 : (P_full xq).coeff idx = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_full_deg xq) hgt)
      have h2 : q.coeff idx = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg hgt)
      rw [h1, h2]
  rw [← hP_eq_q]
  exact hP_full_comp xq

/-! ### 5. Main Certificate-to-Universality Theorem (`universal_of_certifyForward174`) -/

set_option maxHeartbeats 800000 in
theorem universal_of_certifyForward174 (rec : Record67)
    (hcert : certifyForward174 rec = true) :
    Spectra.Universal rec.m rec.r := by
  unfold certifyForward174 at hcert
  dsimp only at hcert
  set n := rec.active.length
  set m := rec.m
  set r := rec.r
  by_cases hmeta :
      (rec.word.length == m &&
       n + m + 1 == r &&
       hasNoDupNat rec.active &&
       rec.active.all (fun j => j < rec.weights.length) &&
       rec.precond174.length == n &&
       rec.precond174.all (fun row => row.length == n)) = true
  · simp only [hmeta, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    have hmeta_parts := hmeta
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmeta_parts
    rcases hmeta_parts with ⟨⟨⟨⟨⟨hword_len, hdim⟩, _⟩, _⟩, hpre_len⟩, hpre_rows⟩
    cases hrun : runForward174 rec.word (makeParamJets174 rec.weights rec.active) with
    | none => simp [hrun] at hcert
    | some pairWT =>
      rcases pairWT with ⟨WJ, topJ⟩
      simp only [hrun] at hcert
      cases hlastJ : WJ.getLast? with
      | none => simp [hlastJ] at hcert
      | some lastPair =>
        rcases lastPair with ⟨topDeg, lastPJ⟩
        simp only [hlastJ] at hcert
        by_cases htop_ne : (topDeg != r) = true
        · simp [htop_ne] at hcert
        · simp only [htop_ne, Bool.false_eq_true, ↓reduceIte] at hcert
          have htop_eq : topDeg = r := by
            simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr htop_ne
          subst htop_eq
          set fj := extractNonpivotJets174 r n WJ topJ
          by_cases hfj_ne : (fj.length != n) = true
          · simp [hfj_ne] at hcert
          · simp only [hfj_ne, Bool.false_eq_true, ↓reduceIte] at hcert
            have hfj_len : fj.length = n := by
              simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hfj_ne
            set bCols := transposeInt n rec.precond174
            set zeroVec := List.replicate n iZero
            set zeroMat := List.replicate n zeroVec
            cases hacc : accumPrecond174 n bCols fj zeroVec zeroMat with
            | none => simp [hacc] at hcert
            | some sp =>
              rcases sp with ⟨steps, prods⟩
              simp only [hacc] at hcert
              obtain ⟨E, WR, topR, hwf, hone, hcomp_E, ⟨topDegR, hlastR, hlastJ2⟩, htopV⟩ :=
                runForward174_sound rec.word (makeParamJets174_valid rec.weights rec.active) hrun
              have hlast_eq : (topDegR, topJ) = (r, lastPJ) :=
                Option.some.inj (hlastJ2.symm.trans hlastJ)
              have hr_deg : topDegR = r := congrArg Prod.fst hlast_eq
              rw [hr_deg] at hlastR hlastJ2
              clear topDegR hr_deg hlast_eq
              have htop_mem : (r, topR) ∈ WR := List.mem_of_getLast? hlastR
              have htopR_len : topR.length = r + 1 := hwf.len_eq _ htop_mem
              have hWJ_len : WJ.length = m + 1 := by
                rw [runForward174_length rec.word _ hrun, hword_len]
              have hWR_len : WR.length = m + 1 := by
                rw [← hwf.rel.length_eq, hWJ_len]
              let realNP := extractNonpivotReal r WJ 0 topR
              have hnp_rel : List.Forall₂ (NonpivRel n) fj realNP :=
                extractNonpivot_rel r WJ 0 htopV
              have hrealNP_len : realNP.length = n := by
                rw [← hnp_rel.length_eq, hfj_len]
              obtain ⟨hnp_props, hnp_cover⟩ := extractNonpivotReal_mem_props r WJ 0 topR
              let nonpivDeg : Fin n → ℕ := fun p => (realNP[p.val]'(by omega)).1
              let Φ : VecN n → VecN n := fun u p => (realNP[p.val]'(by omega)).2 u
              have hnp_entry : ∀ p : Fin n,
                  NonpivRel n (fj[p.val]'(by omega)) (realNP[p.val]'(by omega)) := by
                intro p
                have hp := (List.forall₂_iff_get.mp hnp_rel).2 p.val (by omega) (by omega)
                simpa only [List.get_eq_getElem] using hp
              have hΦ_coeff : ∀ (u : VecN n) (p : Fin n),
                  Φ u p = (evalPoly topR u).coeff (nonpivDeg p) := by
                intro u p
                have hmem : realNP[p.val]'(by omega) ∈ realNP := List.getElem_mem _
                obtain ⟨_, _, _, _, hget⟩ := hnp_props _ hmem
                rw [evalPoly_coeff]
                simpa [Φ, nonpivDeg] using congrFun hget.symm u
              have hΦ_an_comp : ∀ (p : Fin n) (u : VecN n), AnalyticAt ℝ (fun v => Φ v p) u :=
                fun p u => (hnp_entry p).an u
              have hΦ_an : ∀ u : VecN n, AnalyticAt ℝ Φ u :=
                fun u => analyticAt_vecN (fun p => hΦ_an_comp p u)
              have hΦ_fderiv_comp : ∀ (u : VecN n) (p k : Fin n),
                  (fderiv ℝ Φ u (Pi.single k 1)) p =
                    fderiv ℝ (fun v => Φ v p) u (Pi.single k 1) := by
                intro u p k
                have hd : HasFDerivAt Φ (ContinuousLinearMap.pi fun q => fderiv ℝ (fun w => Φ w q) u) u :=
                  hasFDerivAt_pi.mpr fun q => (hΦ_an_comp q u).differentiableAt.hasFDerivAt
                rw [hd.fderiv]
                rfl
              obtain ⟨hbCols_len0, hbCols_rows, hbCols_entry⟩ :=
                transposeInt_spec n rec.precond174 hpre_rows
              have hbCols_len : bCols.length = n := hbCols_len0
              let A : Matrix (Fin n) (Fin n) ℝ :=
                fun i p => (intAt rec.precond174 i.val p.val : ℝ) / S174R
              have hrel_bfj : List.Forall₂
                  (fun (bCol : List Int) (pair : I174 × List I174) =>
                    bCol.length = n ∧ pair.2.length = n) bCols fj := by
                rw [List.forall₂_iff_get]
                refine ⟨by omega, fun idx h1 h2 => ⟨?_, ?_⟩⟩
                · rw [← hpre_len]
                  exact hbCols_rows _ (List.getElem_mem h1)
                · simpa only [List.get_eq_getElem] using (hnp_entry ⟨idx, by omega⟩).grad_len
              have hf0_mem : ∀ idx < fj.length,
                  ((fj[idx]?).map Prod.fst).getD iZero |>.Mem
                    (if h : idx < n then Φ 0 ⟨idx, h⟩ else 0) := by
                intro idx hidx
                have hlt : idx < n := by omega
                simp only [hlt, ↓reduceDIte, List.getElem?_eq_getElem hidx, Option.map_some,
                  Option.getD_some]
                exact (hnp_entry ⟨idx, hlt⟩).cMem
              have hdf_mem : ∀ idx < fj.length, ∀ u ∈ Box72 n, ∀ k : Fin n,
                  (((fj[idx]?).map Prod.snd).getD [])[k.val]?.getD iZero |>.Mem
                    (if h : idx < n then fderiv ℝ (fun v => Φ v ⟨idx, h⟩) u (Pi.single k 1) else 0) := by
                intro idx hidx u hu k
                have hlt : idx < n := by omega
                simp only [hlt, ↓reduceDIte, List.getElem?_eq_getElem hidx, Option.map_some,
                  Option.getD_some]
                exact (hnp_entry ⟨idx, hlt⟩).gMem u hu k
              have hzv_len : zeroVec.length = n := by simp [zeroVec]
              have hzm_len : zeroMat.length = n := by simp [zeroMat]
              have hzm_rows : ∀ row ∈ zeroMat, row.length = n := by
                intro row hrow
                simp [zeroMat, zeroVec] at hrow
                rcases hrow with ⟨_, rfl⟩
                simp
              have hzv_mem : ∀ i : Fin n, (zeroVec[i.val]?.getD iZero).Mem 0 := by
                intro i
                simp [zeroVec, i.isLt, iZero_mem]
              have hzm_mem : ∀ i k : Fin n, ((zeroMat[i.val]?.getD [])[k.val]?.getD iZero).Mem 0 := by
                intro i k
                simp [zeroMat, zeroVec, i.isLt, k.isLt, iZero_mem]
              obtain ⟨hchk_len, hchk⟩ := checkStepAndDefect174_sound 0 steps prods hcert
              obtain ⟨hsteps_len, hprods_len, hprods_rows, hsteps_mem, _⟩ :=
                accumPrecond174_sound n bCols fj hrel_bfj
                  (fun idx => if h : idx < n then Φ 0 ⟨idx, h⟩ else 0)
                  (fun idx k => if h : idx < n then fderiv ℝ (fun v => Φ v ⟨idx, h⟩) 0 (Pi.single k 1) else 0)
                  hf0_mem
                  (fun idx hidx k => hdf_mem idx hidx 0 (by simp [Box72, δ72_pos.le]) k)
                  zeroVec hzv_len (fun _ => 0) hzv_mem
                  zeroMat hzm_len hzm_rows (fun _ _ => 0) hzm_mem hacc
              let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, |A i j|
              have hM_nonneg : 0 ≤ M :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
              have hA_norm : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ M * 1 := by
                intro i
                rw [mul_one]
                dsimp [M]
                exact Finset.single_le_sum
                  (f := fun i' : Fin n => ∑ j : Fin n, |A i' j|)
                  (fun i' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  (Finset.mem_univ i)
              have hRes : ∀ i : Fin n, |(A *ᵥ (Φ 0 - 0)) i| ≤ (δ72 / 4) * 1 := by
                intro i
                rw [sub_zero, mul_one]
                have hsm := hsteps_mem i
                have heq_sum : (0 : ℝ) + ∑ idx : Fin bCols.length,
                      ((intAt bCols idx.val i.val : ℝ) / S174R) *
                        (if h : idx.val < n then Φ 0 ⟨idx.val, h⟩ else 0) =
                    (A *ᵥ Φ 0) i := by
                  rw [zero_add, fin_sum_cast hbCols_len
                    (fun k => ((intAt bCols k i.val : ℝ) / S174R) *
                      (if h : k < n then Φ 0 ⟨k, h⟩ else 0))]
                  change _ = ∑ p : Fin n, A i p * Φ 0 p
                  refine Finset.sum_congr rfl fun p _ => ?_
                  simp only [p.isLt, ↓reduceDIte, A]
                  rw [hbCols_entry p.val p.isLt i.val (by omega)]
                rw [heq_sum] at hsm
                have hmag := iMag_abs_le hsm
                have hstep_lt : 4 * iMag (steps[i.val]?.getD iZero) < RAD102 :=
                  (hchk i.val (by omega)).1
                have hstep_r : (4 : ℝ) * (iMag (steps[i.val]?.getD iZero) : ℝ) < RAD102R := by
                  rw [← RAD102_cast]
                  exact_mod_cast hstep_lt
                have h1 : 4 * |(A *ᵥ Φ 0) i| * S174R < RAD102R := by linarith
                unfold δ72
                rw [div_div, le_div_iff₀ (mul_pos S174R_pos (by norm_num : (0 : ℝ) < 4))]
                linarith
              have hDef : ∀ z : VecN n, (∀ i, |z i - 0| ≤ δ72 * 1) → ∀ i : Fin n,
                  ∑ k : Fin n,
                    |(if i = k then (1 : ℝ) else 0) -
                      ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p| * 1 ≤ (1 / 4 : ℝ) * 1 := by
                intro z hz i
                have hz_box : z ∈ Box72 n := by
                  change ‖z‖ ≤ δ72
                  rw [pi_norm_le_iff_of_nonneg δ72_pos.le]
                  intro l
                  simpa using hz l
                obtain ⟨_, _, _, _, hprods_z⟩ :=
                  accumPrecond174_sound n bCols fj hrel_bfj
                    (fun idx => if h : idx < n then Φ 0 ⟨idx, h⟩ else 0)
                    (fun idx k => if h : idx < n then fderiv ℝ (fun v => Φ v ⟨idx, h⟩) z (Pi.single k 1) else 0)
                    hf0_mem
                    (fun idx hidx k => hdf_mem idx hidx z hz_box k)
                    zeroVec hzv_len (fun _ => 0) hzv_mem
                    zeroMat hzm_len hzm_rows (fun _ _ => 0) hzm_mem hacc
                have hi_prods : i.val < prods.length := by omega
                let pRow := prods[i.val]'hi_prods
                have hpRow_eq : prods[i.val]?.getD [] = pRow := by
                  simp [pRow, List.getElem?_eq_getElem hi_prods]
                have hpRow_len : pRow.length = n := hprods_rows pRow (List.getElem_mem hi_prods)
                have hgap_int : 4 * (∑ k : Fin n,
                    iMag (iSub (if i.val = k.val then iOne else iZero)
                      (pRow[k.val]'(by omega)))) < S174 := by
                  have h2 := (hchk i.val (by omega)).2
                  dsimp only at h2
                  have hsum_eq : (∑ k : Fin (prods[i.val]?.getD []).length,
                      iMag (iSub (if (0 + i.val) == k.val then iOne else iZero)
                        ((prods[i.val]?.getD [])[k]))) =
                    ∑ k : Fin n,
                      iMag (iSub (if i.val = k.val then iOne else iZero)
                        (pRow[k.val]'(by omega))) := by
                    have hlen_get : (prods[i.val]?.getD []).length = n := by
                      rw [hpRow_eq]; exact hpRow_len
                    have hrewrite1 : (∑ k : Fin (prods[i.val]?.getD []).length,
                        iMag (iSub (if (0 + i.val) == k.val then iOne else iZero)
                          ((prods[i.val]?.getD [])[k]))) =
                      ∑ k : Fin (prods[i.val]?.getD []).length,
                        iMag (iSub (if (0 + i.val) == k.val then iOne else iZero)
                          ((prods[i.val]?.getD [])[k.val]?.getD iZero)) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      have h1 : (prods[i.val]?.getD [])[k.val]?.getD iZero =
                          (prods[i.val]?.getD [])[k] := by
                        rw [List.getElem?_eq_getElem k.isLt, Option.getD_some]
                        rfl
                      rw [h1]
                    rw [hrewrite1, fin_sum_cast hlen_get
                      (fun kv => iMag (iSub (if (0 + i.val) == kv then iOne else iZero)
                        ((prods[i.val]?.getD [])[kv]?.getD iZero)))]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have h1 : (prods[i.val]?.getD [])[k.val]?.getD iZero =
                        pRow[k.val]'(by omega) := by
                      rw [hpRow_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
                    rw [h1]
                    by_cases hik : i.val = k.val <;> simp [hik]
                  rwa [hsum_eq] at h2
                have hgap_r : (4 : ℝ) * (∑ k : Fin n,
                    (iMag (iSub (if i.val = k.val then iOne else iZero)
                      (pRow[k.val]'(by omega))) : ℝ)) < S174R := by
                  rw [← S174_cast]
                  exact_mod_cast hgap_int
                have hterm_le : ∀ k : Fin n,
                    |(if i = k then (1 : ℝ) else 0) -
                      ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p| * S174R ≤
                    (iMag (iSub (if i.val = k.val then iOne else iZero)
                      (pRow[k.val]'(by omega))) : ℝ) := by
                  intro k
                  have hpm := hprods_z i k
                  have hget_p : (prods[i.val]?.getD [])[k.val]?.getD iZero =
                      pRow[k.val]'(by omega) := by
                    rw [hpRow_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
                  rw [hget_p] at hpm
                  have heq_p : (0 : ℝ) + ∑ idx : Fin bCols.length,
                        ((intAt bCols idx.val i.val : ℝ) / S174R) *
                          (if h : idx.val < n then fderiv ℝ (fun v => Φ v ⟨idx.val, h⟩) z (Pi.single k 1) else 0) =
                      ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p := by
                    rw [zero_add, fin_sum_cast hbCols_len
                      (fun kv => ((intAt bCols kv i.val : ℝ) / S174R) *
                        (if h : kv < n then fderiv ℝ (fun v => Φ v ⟨kv, h⟩) z (Pi.single k 1) else 0))]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    simp only [p.isLt, ↓reduceDIte, A]
                    rw [hbCols_entry p.val p.isLt i.val (by omega), hΦ_fderiv_comp z p k]
                  rw [heq_p] at hpm
                  have htarg : (if i.val = k.val then iOne else iZero).Mem
                      (if i = k then (1 : ℝ) else 0) := by
                    by_cases hik : i = k
                    · subst hik; simp [iOne_mem]
                    · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
                      simp [hik, hne, iZero_mem]
                  exact iMag_abs_le (iSub_mem htarg hpm)
                have hsum_le : (∑ k : Fin n,
                    |(if i = k then (1 : ℝ) else 0) -
                      ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p|) * S174R ≤
                    ∑ k : Fin n,
                      (iMag (iSub (if i.val = k.val then iOne else iZero)
                        (pRow[k.val]'(by omega))) : ℝ) := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_le_sum fun k _ => hterm_le k
                simp only [mul_one]
                have h3 : 4 * (∑ k : Fin n,
                    |(if i = k then (1 : ℝ) else 0) -
                      ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p|) * S174R < S174R := by
                  linarith
                have h4 : 4 * (∑ k : Fin n,
                    |(if i = k then (1 : ℝ) else 0) -
                      ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p|) < 1 := by
                  have h5 : (4 * ∑ k : Fin n,
                      |(if i = k then (1 : ℝ) else 0) -
                        ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p|) * S174R < 1 * S174R := by
                    linarith
                  exact lt_of_mul_lt_mul_right h5 S174R_pos.le
                linarith
              obtain ⟨ρOpen, ψ, hρ_pos, hψ_spec⟩ :=
                weighted_box_analytic_inverse (0 : VecN n) (0 : VecN n) (fun _ => 1)
                  (fun _ => zero_lt_one) Φ A δ72_pos
                  (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
                  (div_nonneg δ72_pos.le (by norm_num)) hM_nonneg le_rfl
                  (by linarith [δ72_pos])
                  (fun z _ => hΦ_an z) hA_norm hRes hDef
              obtain ⟨_, hΦ_uStar, _, hΦ_bij, _⟩ :=
                hψ_spec 0 (fun _ => by simpa using hρ_pos)
              have hnp_bounds : ∀ p : Fin n, 1 ≤ nonpivDeg p ∧ nonpivDeg p < r := by
                intro p
                have hmem : realNP[p.val]'(by omega) ∈ realNP := List.getElem_mem _
                obtain ⟨_, h1, h2, _, _⟩ := hnp_props _ hmem
                exact ⟨h1, h2⟩
              have hnp_cover_deg : ∀ k : ℕ, 1 ≤ k → k < r → memPivots k WJ = false →
                  ∃ p : Fin n, nonpivDeg p = k := by
                intro k hk1 hkl hmp_f
                obtain ⟨φ, hφ_mem⟩ := hnp_cover k (by omega) (by omega) hk1 hkl hmp_f
                change (k, φ) ∈ realNP at hφ_mem
                rw [List.mem_iff_getElem] at hφ_mem
                rcases hφ_mem with ⟨idx, hidx, heq_np⟩
                have hlt : idx < n := by rw [← hrealNP_len]; exact hidx
                exact ⟨⟨idx, hlt⟩, congrArg Prod.fst heq_np⟩
              exact universal_of_bank_regular_zero hdim E WJ WR topJ topR hwf hone
                (fun u q hq => by rw [← hword_len]; exact hcomp_E u q hq)
                hWR_len hlastR htopV nonpivDeg hnp_bounds hnp_cover_deg
                Φ hΦ_an_comp hΦ_coeff (ψ 0) hΦ_uStar hΦ_bij
  · have hm_f := Bool.eq_false_iff.mpr hmeta
    simp [hm_f] at hcert

/-! ### 6. Certified `Universal 7 r` (`r = 33..40` and `r ≤ 40`) -/

theorem universal_five_15 : Spectra.Universal 5 15 :=
  universal_of_certifyForward174 rec0 forward174_rec0

theorem universal_five_16 : Spectra.Universal 5 16 :=
  universal_of_certifyForward174 rec1 forward174_rec1

theorem universal_five_17 : Spectra.Universal 5 17 :=
  universal_of_certifyForward174 rec2 forward174_rec2

theorem universal_seven_33 : Spectra.Universal 7 33 :=
  universal_of_certifyForward174 rec11 forward174_rec11

theorem universal_seven_34 : Spectra.Universal 7 34 :=
  universal_of_certifyForward174 rec12 forward174_rec12

theorem universal_seven_35 : Spectra.Universal 7 35 :=
  universal_of_certifyForward174 rec13 forward174_rec13

theorem universal_seven_36 : Spectra.Universal 7 36 :=
  universal_of_certifyForward174 rec14 forward174_rec14

theorem universal_seven_37 : Spectra.Universal 7 37 :=
  universal_of_certifyForward174 rec15 forward174_rec15

theorem universal_seven_38 : Spectra.Universal 7 38 :=
  universal_of_certifyForward174 rec16 forward174_rec16

theorem universal_seven_39 : Spectra.Universal 7 39 :=
  universal_of_certifyForward174 rec17 forward174_rec17

theorem universal_seven_40 : Spectra.Universal 7 40 :=
  universal_of_certifyForward174 rec18 forward174_rec18

/-- Seven multiplications compute every real univariate polynomial of exact degree `r ≤ 40`. -/
theorem universal_seven_through_forty {r : ℕ} (hr : r ≤ 40) :
    Spectra.Universal 7 r := by
  by_cases h28 : r ≤ 28
  · exact (Spectra.through_twenty_eight h28).mono (by decide)
  · have hge29 : 29 ≤ r := by omega
    interval_cases r
    · exact (Spectra.through_twenty_eight (by decide : 28 ≤ 28)).one_more
    · exact Spectra.thirty.mono (by decide)
    · exact Spectra.thirty.one_more
    · exact Spectra.thirty_two
    · exact universal_seven_33
    · exact universal_seven_34
    · exact universal_seven_35
    · exact universal_seven_36
    · exact universal_seven_37
    · exact universal_seven_38
    · exact universal_seven_39
    · exact universal_seven_40

end

end Ch6Upper.Real67
