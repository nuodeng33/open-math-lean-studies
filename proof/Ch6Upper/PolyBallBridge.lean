module

public import Mathlib.Tactic
public import Ch6Upper.PolyBallSoundness

/-!
# Generic `B224` Certificate → `weighted_box_analytic_inverse` Bridge

Turns a kernel-verified `B224` matrix check (`checkWeightedCert224`) plus `PolyAnalyticAt` and
`PolyDiffAt` into an immediate call to `Ch6Upper.BoxInverse.weighted_box_analytic_inverse`,
reusable across `SEVEN-42`, `EIGHT-55` (both charts), and `CUBIC-LINE` (`32, 44, 56`).
-/

@[expose] public section
open Polynomial BigOperators
open scoped Matrix

namespace Ch6Upper.Dyadic224

def listGetInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetInt xs k

def listGetRowInt : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => listGetRowInt rs k

def listGetRowB224 : List (List B224) → Nat → List B224
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => listGetRowB224 rs k

/-- Kernel-checkable weighted certificate verifier on `U224^2` integer arithmetic (zero rounding):
- `normBoundNum`: integer such that `∑_j |A_{ij}| ≤ normBoundNum * wt_i / U224` (Wait: `rowAbsSumInt` has scale `U224`, so `rowAbsSumInt ≤ normBoundNum * wtInt_i`, i.e., `M = normBoundNum / (U224 * wtScale)` when `wt_i = wtInt_i / wtScale`).
- Actually even simpler: pass integer `wtInt` (positive, with real weight `wt i = (wtInt[i] : ℝ) / wtScaleR`),
  and check:
  * `rowAbsSumInt aRow * normDen ≤ normNum * w_i` (meaning `∑_j |A_{ij}| ≤ (normNum / (normDen * U224)) * wtInt_i`)
  * `rowResidualBoundSq aRow fCenter * etaDen ≤ etaNum * w_i` (meaning `|(A * (Φ z₀ - y*))_i| ≤ (etaNum / (etaDen * U224^2)) * wtInt_i`)
  * `rowWeightedDefectBoundSq i aRow jacCols wtInt * defDen ≤ defNum * w_i` (meaning `∑_k |(I - A J)_{ik}| * wtInt_k ≤ (defNum / (defDen * U224^2)) * wtInt_i`)
-/
def checkWeightedRow224 (i : Nat) (aRow : List Int) (fCenter : List B224)
    (jacCols : List (List B224)) (wtInt : List Int)
    (normNum normDen etaNum etaDen defNum defDen : Int) : Bool :=
  let wi := listGetInt wtInt i
  decide (0 < wi) &&
  decide (rowAbsSumInt aRow * normDen ≤ normNum * wi) &&
  decide (rowResidualBoundSq aRow fCenter * etaDen ≤ etaNum * wi) &&
  decide (rowWeightedDefectBoundSq i aRow jacCols wtInt * defDen ≤ defNum * wi)

def checkWeightedCert224 (n : Nat) (Amat : List (List Int)) (fCenter : List B224)
    (jacCols : List (List B224)) (wtInt : List Int)
    (normNum normDen etaNum etaDen defNum defDen : Int) : Bool :=
  (Amat.length == n) && (fCenter.length == n) && (jacCols.length == n) && (wtInt.length == n) &&
  Amat.all (fun r => r.length == n) &&
  jacCols.all (fun c => c.length == n) &&
  (List.range n).all fun i =>
    checkWeightedRow224 i (listGetRowInt Amat i) fCenter jacCols wtInt
      normNum normDen etaNum etaDen defNum defDen

lemma rowAbsSumInt_eq_sum : ∀ (xs : List Int) (acc : Int),
    xs.foldl (fun a x => a + (x.natAbs : Int)) acc = acc + (xs.map (fun x => (x.natAbs : Int))).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [rowAbsSumInt_eq_sum xs (acc + (x.natAbs : Int))]
    ring

lemma list_sum_fin {α : Type*} [AddCommMonoid α] :
    ∀ (l : List α), l.sum = ∑ i : Fin l.length, l[i]
  | [] => by simp
  | x :: xs => by
    rw [List.sum_cons]
    change x + xs.sum = ∑ i : Fin (xs.length + 1), (x :: xs)[i]
    rw [Fin.sum_univ_succ]
    congr 1
    exact list_sum_fin xs

lemma fin_sum_cast {k n : ℕ} (h : k = n) (f : ℕ → ℝ) :
    (∑ i : Fin k, f i.val) = ∑ j : Fin n, f j.val := by
  subst h; rfl

lemma pGet_eq_getElem : ∀ (l : List B224) (i : ℕ) (hi : i < l.length),
    pGet l i = l[i]
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => pGet_eq_getElem xs i (Nat.lt_of_succ_lt_succ hi)

lemma zipWith_sum_fin {n : ℕ} (as : List Int) (xs : List ℝ)
    (ha : as.length = n) (hx : xs.length = n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, xs[i.val]'(by omega) = f i) :
    (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs).sum =
      ∑ i : Fin n, ((as[i.val]'(by omega) : ℝ) / U224R) * f i := by
  subst ha
  have hlen : (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs).length = as.length := by
    simp [hx]
  rw [list_sum_fin]
  have h1 : (∑ i : Fin (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs).length,
      (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs)[i]) =
      ∑ i : Fin as.length,
        ((as[i.val]'(by omega) : ℝ) / U224R) * f i := by
    have h2 := fin_sum_cast hlen (fun k =>
      if hk : k < (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs).length then
        (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs)[k]
      else 0)
    calc (∑ i : Fin _, (List.zipWith _ as xs)[i])
        = ∑ i : Fin _, (if hk : i.val < (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs).length then
            (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs)[i.val] else 0) := by
          refine Finset.sum_congr rfl fun i _ => by simp only [i.isLt, ↓reduceDIte]; rfl
      _ = ∑ j : Fin as.length, (if hk : j.val < (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs).length then
            (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs)[j.val] else 0) := h2
      _ = ∑ j : Fin as.length, ((as[j.val]'(by omega) : ℝ) / U224R) * f j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : j.val < (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs).length := by omega
          simp only [hj, ↓reduceDIte, List.getElem_zipWith, hf j]
  exact h1

lemma rowAbsSumInt_cast {n : ℕ} (row : List Int) (hlen : row.length = n) :
    ((rowAbsSumInt row : Int) : ℝ) / U224R =
      ∑ j : Fin n, |(row[j.val]'(by omega) : ℝ) / U224R| := by
  subst hlen
  induction row with
  | nil => simp [rowAbsSumInt]
  | cons a xs ih =>
    unfold rowAbsSumInt at ih ⊢
    rw [rowAbsSumInt_eq_sum, zero_add] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    change (((a.natAbs : Int) + (List.map (fun x : Int => (x.natAbs : Int)) xs).sum : Int) : ℝ) / U224R =
      ∑ j : Fin (xs.length + 1), |((a :: xs)[j.val] : ℝ) / U224R|
    rw [Fin.sum_univ_succ]
    push_cast at ih ⊢
    rw [add_div, ih]
    congr 1
    simp [abs_div, abs_of_pos U224R_pos]

lemma listGetInt_eq_getElem : ∀ (l : List Int) (i : ℕ) (hi : i < l.length),
    listGetInt l i = l[i]
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => listGetInt_eq_getElem xs i (Nat.lt_of_succ_lt_succ hi)

lemma listGetRowInt_eq_getElem : ∀ (l : List (List Int)) (i : ℕ) (hi : i < l.length),
    listGetRowInt l i = l[i]
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => listGetRowInt_eq_getElem xs i (Nat.lt_of_succ_lt_succ hi)

lemma listGetRowB224_eq_getElem : ∀ (l : List (List B224)) (i : ℕ) (hi : i < l.length),
    listGetRowB224 l i = l[i]
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => listGetRowB224_eq_getElem xs i (Nat.lt_of_succ_lt_succ hi)

lemma rowResidualBoundSq_spec {n : ℕ} (aRow : List Int) (fCenter : List B224) (fReal : Fin n → ℝ)
    (ha : aRow.length = n) (hf : fCenter.length = n)
    (hmem : ∀ j : Fin n, (fCenter[j.val]'(by omega)).Mem (fReal j)) :
    |∑ j : Fin n, ((aRow[j.val]'(by omega) : ℝ) / U224R) * fReal j| ≤
      (rowResidualBoundSq aRow fCenter : ℝ) / (U224R * U224R) := by
  let xs : List ℝ := List.ofFn fReal
  have hxs_len : xs.length = fCenter.length := by simp [xs, hf]
  have hdot := dotIntB224_sound aRow fCenter xs 0 0 0 (by omega) hxs_len
    (by simp) (by
      intro i hi hxi
      have hi' : i < n := by omega
      simpa [xs] using hmem ⟨i, hi'⟩)
  dsimp only at hdot
  rw [zero_add] at hdot
  have hzip := zipWith_sum_fin aRow xs ha (by simp [xs]) fReal (fun j => by simp [xs])
  rw [hzip] at hdot
  unfold rowResidualBoundSq
  set res := dotIntB224 aRow fCenter (0, 0)
  change |∑ j : Fin n, ((aRow[j.val]'(by omega) : ℝ) / U224R) * fReal j| ≤
    (((res.1.natAbs : Int) + res.2 : Int) : ℝ) / (U224R * U224R)
  push_cast
  rw [add_div]
  have htri : |∑ j : Fin n, ((aRow[j.val]'(by omega) : ℝ) / U224R) * fReal j| ≤
      |(∑ j : Fin n, ((aRow[j.val]'(by omega) : ℝ) / U224R) * fReal j) -
        (res.1 : ℝ) / (U224R * U224R)| + |(res.1 : ℝ) / (U224R * U224R)| := by
    have := abs_add_le ((∑ j : Fin n, ((aRow[j.val]'(by omega) : ℝ) / U224R) * fReal j) -
        (res.1 : ℝ) / (U224R * U224R)) ((res.1 : ℝ) / (U224R * U224R))
    simpa using this
  have hdiv : |(res.1 : ℝ) / (U224R * U224R)| = |(res.1 : ℝ)| / (U224R * U224R) := by
    rw [abs_div, abs_of_pos (mul_pos U224R_pos U224R_pos)]
  linarith

lemma rowWeightedDefectBoundSq_go_spec :
    ∀ (rowIdx colIdx : ℕ) (aRow : List Int) (jacCols : List (List B224)) (wtInt : List Int)
      (acc : Int) (n : ℕ) (Jreal : ℕ → Fin n → ℝ)
      (ha : aRow.length = n) (hlen : jacCols.length = wtInt.length)
      (hclen : ∀ c ∈ jacCols, c.length = n)
      (_hwpos : ∀ w ∈ wtInt, (0 : Int) ≤ w),
      (∀ t (ht : t < jacCols.length) (p : Fin n),
        ((jacCols[t])[p.val]'(by have := hclen _ (List.getElem_mem ht); omega)).Mem (Jreal (colIdx + t) p)) →
      (acc : ℝ) / (U224R * U224R) +
        ∑ t : Fin jacCols.length,
          |(if rowIdx = colIdx + t.val then (1 : ℝ) else 0) -
            ∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal (colIdx + t.val) p| *
            (wtInt[t.val]'(by omega) : ℝ) ≤
        (rowWeightedDefectBoundSq.go rowIdx aRow colIdx jacCols wtInt acc : ℝ) / (U224R * U224R)
  | _, _, _, [], [], acc, _, _, _, _, _, _, _ => by simp [rowWeightedDefectBoundSq.go]
  | rowIdx, colIdx, aRow, col :: cols, w :: ws, acc, n, Jreal, ha, hlen, hclen, hwpos, hmem => by
    simp only [List.length_cons] at hlen ⊢
    have hcol_len : col.length = n := hclen col List.mem_cons_self
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwpos w List.mem_cons_self
    let xs : List ℝ := List.ofFn (Jreal colIdx)
    have hdot := dotIntB224_sound aRow col xs 0 0 0 (by omega) (by simp [xs, hcol_len])
      (by simp) (by
        intro p hp hxp
        have hp' : p < n := by omega
        simpa [xs] using hmem 0 (Nat.zero_lt_succ _) ⟨p, hp'⟩)
    dsimp only at hdot
    rw [zero_add] at hdot
    have hzip := zipWith_sum_fin aRow xs ha (by simp [xs]) (Jreal colIdx) (fun p => by simp [xs])
    rw [hzip] at hdot
    set res := dotIntB224 aRow col (0, 0)
    let target : Int := cond (rowIdx == colIdx) U224Sq 0
    have htarget : (target : ℝ) / (U224R * U224R) = if rowIdx = colIdx then (1 : ℝ) else 0 := by
      dsimp [target]
      by_cases hrc : rowIdx = colIdx
      · subst hrc
        have hpos : U224R * U224R ≠ 0 := ne_of_gt (mul_pos U224R_pos U224R_pos)
        simp [U224Sq_cast, div_self hpos]
      · have hne : (rowIdx == colIdx) = false := beq_false_of_ne hrc
        simp [hne, hrc]
    have hterm : |(if rowIdx = colIdx then (1 : ℝ) else 0) -
        ∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal colIdx p| ≤
        ((((target - res.1).natAbs : Int) + res.2 : Int) : ℝ) / (U224R * U224R) := by
      rw [← htarget]
      push_cast
      rw [add_div]
      have heq : (target : ℝ) / (U224R * U224R) -
          ∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal colIdx p =
          ((target : ℝ) - (res.1 : ℝ)) / (U224R * U224R) -
          ((∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal colIdx p) -
            (res.1 : ℝ) / (U224R * U224R)) := by ring
      rw [heq]
      have htri := abs_sub ((target : ℝ) - (res.1 : ℝ) / (U224R * U224R))
        (((∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal colIdx p) -
            (res.1 : ℝ) / (U224R * U224R)))
      have htri2 := abs_sub (((target : ℝ) - (res.1 : ℝ)) / (U224R * U224R))
        ((∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal colIdx p) -
          (res.1 : ℝ) / (U224R * U224R))
      have hdiv : |((target : ℝ) - (res.1 : ℝ)) / (U224R * U224R)| =
          |(target : ℝ) - (res.1 : ℝ)| / (U224R * U224R) := by
        rw [abs_div, abs_of_pos (mul_pos U224R_pos U224R_pos)]
      linarith
    have hterm_w : |(if rowIdx = colIdx then (1 : ℝ) else 0) -
        ∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal colIdx p| * (w : ℝ) ≤
        (((((target - res.1).natAbs : Int) + res.2) * w : Int) : ℝ) / (U224R * U224R) := by
      have hm := mul_le_mul_of_nonneg_right hterm hw0
      have hcast : (((((target - res.1).natAbs : Int) + res.2) * w : Int) : ℝ) / (U224R * U224R) =
          ((((target - res.1).natAbs : Int) + res.2 : Int) : ℝ) / (U224R * U224R) * (w : ℝ) := by
        push_cast; ring
      rw [hcast]; exact hm
    let entry : Int := (((target - res.1).natAbs : Int) + res.2) * w
    have ih := rowWeightedDefectBoundSq_go_spec rowIdx (colIdx + 1) aRow cols ws (acc + entry) n Jreal
      ha (by omega) (fun c hc => hclen c (List.mem_cons_of_mem _ hc))
      (fun w' hw' => hwpos w' (List.mem_cons_of_mem _ hw'))
      (fun t ht p => by
        have h' := hmem (t + 1) (Nat.succ_lt_succ ht) p
        have hadd : colIdx + (t + 1) = colIdx + 1 + t := by omega
        simpa [hadd] using h')
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    have htail_eq :
        (∑ x : Fin cols.length,
          |(if rowIdx = colIdx + (x.val + 1) then (1 : ℝ) else 0) -
            ∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal (colIdx + (x.val + 1)) p| *
            (ws[x.val]'(by omega) : ℝ)) =
        (∑ x : Fin cols.length,
          |(if rowIdx = colIdx + 1 + x.val then (1 : ℝ) else 0) -
            ∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal (colIdx + 1 + x.val) p| *
            (ws[x.val]'(by omega) : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have : colIdx + (x.val + 1) = colIdx + 1 + x.val := by omega
      rw [this]
    rw [htail_eq]
    have hacc_cast : ((acc + entry : Int) : ℝ) / (U224R * U224R) =
        (acc : ℝ) / (U224R * U224R) + (entry : ℝ) / (U224R * U224R) := by
      push_cast; rw [add_div]
    change (acc : ℝ) / (U224R * U224R) +
      (|(if rowIdx = colIdx then (1 : ℝ) else 0) -
          ∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal colIdx p| * (w : ℝ) +
       ∑ x : Fin cols.length,
          |(if rowIdx = colIdx + 1 + x.val then (1 : ℝ) else 0) -
            ∑ p : Fin n, ((aRow[p.val]'(by omega) : ℝ) / U224R) * Jreal (colIdx + 1 + x.val) p| *
            (ws[x.val]'(by omega) : ℝ)) ≤
      (rowWeightedDefectBoundSq.go rowIdx aRow (colIdx + 1) cols ws (acc + entry) : ℝ) / (U224R * U224R)
    linarith [hterm_w, ih, hacc_cast]
  | _, _, _, _ :: _, [], _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _, _, _, [], _ :: _, _, _, _, _, hlen, _, _, _ => by simp at hlen

/-- Master theorem: turns `checkWeightedCert224 = true` + `PolyAnalyticAt` + `PolyDiffAt` into
`Ch6Upper.BoxInverse.weighted_box_analytic_inverse` in one call. -/
theorem analytic_inverse_of_checkWeightedCert224
    {n : ℕ} (Φ : VecN n → VecN n) (z₀ yStar : VecN n)
    (Amat : List (List Int)) (fCenter : List B224) (jacCols : List (List B224))
    (wtInt : List Int) (wtScale R ρ : ℝ)
    (normNum normDen etaNum etaDen defNum defDen : Int)
    (hcert : checkWeightedCert224 n Amat fCenter jacCols wtInt
      normNum normDen etaNum etaDen defNum defDen = true)
    (hwtScale : 0 < wtScale)
    (hnormDen : (0 : Int) < normDen) (hetaDen : (0 : Int) < etaDen) (hdefDen : (0 : Int) < defDen)
    (hnormNum : (0 : Int) ≤ normNum) (hetaNum : (0 : Int) ≤ etaNum) (hdefNum : (0 : Int) ≤ defNum)
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hc1 : (defNum : ℝ) / ((defDen : ℝ) * (U224R * U224R)) < 1)
    (hbudget :
      (etaNum : ℝ) / ((etaDen : ℝ) * (U224R * U224R)) * wtScale +
      ((normNum : ℝ) / ((normDen : ℝ) * U224R) * wtScale) * ρ <
      (1 - (defNum : ℝ) / ((defDen : ℝ) * (U224R * U224R))) * R)
    (hAn : ∀ z : VecN n,
      (∀ i : Fin n, |z i - z₀ i| ≤ R * ((listGetInt wtInt i.val : ℝ) / wtScale)) →
      AnalyticAt ℝ Φ z)
    (hCenterMem : ∀ i : Fin n,
      (pGet fCenter i.val).Mem (Φ z₀ i - yStar i))
    (hJacMem : ∀ z : VecN n,
      (∀ i : Fin n, |z i - z₀ i| ≤ R * ((listGetInt wtInt i.val : ℝ) / wtScale)) →
      ∀ (k p : Fin n),
        (pGet (listGetRowB224 jacCols k.val) p.val).Mem ((fderiv ℝ Φ z (Pi.single k 1)) p)) :
    ∃ (ρOpen : ℝ) (ψ : VecN n → VecN n),
      ρ < ρOpen ∧
      ∀ y : VecN n, (∀ j, |y j - yStar j| < ρOpen) →
        (∀ i : Fin n, |ψ y i - z₀ i| < R * ((listGetInt wtInt i.val : ℝ) / wtScale)) ∧
        Φ (ψ y) = y ∧
        (∀ z' : VecN n,
          (∀ i : Fin n, |z' i - z₀ i| ≤ R * ((listGetInt wtInt i.val : ℝ) / wtScale)) →
          Φ z' = y → z' = ψ y) ∧
        Function.Bijective (fderiv ℝ Φ (ψ y)) ∧
        AnalyticAt ℝ ψ y := by
  -- Unpack checkWeightedCert224
  unfold checkWeightedCert224 at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨hAlen, hfLen⟩, hJlen⟩, hWlen⟩, hArows⟩, hJcols⟩, hRows⟩
  let wt : Fin n → ℝ := fun i => (listGetInt wtInt i.val : ℝ) / wtScale
  have hRowOk : ∀ i : Fin n,
      checkWeightedRow224 i.val (listGetRowInt Amat i.val) fCenter jacCols wtInt
        normNum normDen etaNum etaDen defNum defDen = true :=
    fun i => hRows i.val i.isLt
  have hwt_pos_int : ∀ i : Fin n, (0 : Int) < listGetInt wtInt i.val := by
    intro i
    have h := hRowOk i
    unfold checkWeightedRow224 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  have hwt_pos : ∀ i : Fin n, 0 < wt i := fun i =>
    div_pos (by exact_mod_cast hwt_pos_int i) hwtScale
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (listGetInt (listGetRowInt Amat i.val) j.val : ℝ) / U224R
  let M : ℝ := (normNum : ℝ) / ((normDen : ℝ) * U224R) * wtScale
  let η : ℝ := (etaNum : ℝ) / ((etaDen : ℝ) * (U224R * U224R)) * wtScale
  let c : ℝ := (defNum : ℝ) / ((defDen : ℝ) * (U224R * U224R))
  have hM0 : 0 ≤ M := by
    have h1 : (0 : ℝ) ≤ (normNum : ℝ) := by exact_mod_cast hnormNum
    have h2 : (0 : ℝ) < (normDen : ℝ) := by exact_mod_cast hnormDen
    dsimp [M]; exact mul_nonneg (div_nonneg h1 (mul_nonneg h2.le U224R_pos.le)) hwtScale.le
  have hη0 : 0 ≤ η := by
    have h1 : (0 : ℝ) ≤ (etaNum : ℝ) := by exact_mod_cast hetaNum
    have h2 : (0 : ℝ) < (etaDen : ℝ) := by exact_mod_cast hetaDen
    dsimp [η]; exact mul_nonneg (div_nonneg h1 (mul_nonneg h2.le (mul_nonneg U224R_pos.le U224R_pos.le))) hwtScale.le
  have hc0 : 0 ≤ c := by
    have h1 : (0 : ℝ) ≤ (defNum : ℝ) := by exact_mod_cast hdefNum
    have h2 : (0 : ℝ) < (defDen : ℝ) := by exact_mod_cast hdefDen
    dsimp [c]; exact div_nonneg h1 (mul_nonneg h2.le (mul_nonneg U224R_pos.le U224R_pos.le))
  have hA_norm : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ M * wt i := by
    intro i
    have h := hRowOk i
    unfold checkWeightedRow224 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := h.1.1.2
    have hrow_len : (listGetRowInt Amat i.val).length = n := by
      rw [listGetRowInt_eq_getElem Amat i.val (by omega)]
      exact hArows _ (List.getElem_mem _)
    have hsum := rowAbsSumInt_cast (listGetRowInt Amat i.val) hrow_len
    have hsum_eq : (∑ j : Fin n, |A i j|) =
        ((rowAbsSumInt (listGetRowInt Amat i.val) : Int) : ℝ) / U224R := by
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [A]
      rw [listGetInt_eq_getElem _ j.val (by omega)]
    rw [hsum_eq]
    have h1R : (rowAbsSumInt (listGetRowInt Amat i.val) : ℝ) * (normDen : ℝ) ≤
        (normNum : ℝ) * (listGetInt wtInt i.val : ℝ) := by exact_mod_cast h1
    have hnd : (0 : ℝ) < (normDen : ℝ) := by exact_mod_cast hnormDen
    have hu : (0 : ℝ) < U224R := U224R_pos
    dsimp [M, wt]
    have hne_s : wtScale ≠ 0 := ne_of_gt hwtScale
    have hne_d : (normDen : ℝ) ≠ 0 := ne_of_gt hnd
    have hne_u : U224R ≠ 0 := ne_of_gt hu
    have hmul : (rowAbsSumInt (listGetRowInt Amat i.val) : ℝ) / U224R ≤
        (normNum : ℝ) / ((normDen : ℝ) * U224R) * (listGetInt wtInt i.val : ℝ) := by
      rw [div_le_iff₀ hu]
      have : (rowAbsSumInt (listGetRowInt Amat i.val) : ℝ) ≤
          (normNum : ℝ) * (listGetInt wtInt i.val : ℝ) / (normDen : ℝ) :=
        (le_div_iff₀ hnd).mpr h1R
      calc (rowAbsSumInt (listGetRowInt Amat i.val) : ℝ)
          ≤ (normNum : ℝ) * (listGetInt wtInt i.val : ℝ) / (normDen : ℝ) := this
        _ = (normNum : ℝ) / ((normDen : ℝ) * U224R) * (listGetInt wtInt i.val : ℝ) * U224R := by
            field_simp [hne_d, hne_u]
    calc (rowAbsSumInt (listGetRowInt Amat i.val) : ℝ) / U224R
        ≤ (normNum : ℝ) / ((normDen : ℝ) * U224R) * (listGetInt wtInt i.val : ℝ) := hmul
      _ = (normNum : ℝ) / ((normDen : ℝ) * U224R) * wtScale * ((listGetInt wtInt i.val : ℝ) / wtScale) := by
          field_simp [hne_s]
  have hRes : ∀ i : Fin n, |(A *ᵥ (Φ z₀ - yStar)) i| ≤ η * wt i := by
    intro i
    have h := hRowOk i
    unfold checkWeightedRow224 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 := h.1.2
    have hrow_len : (listGetRowInt Amat i.val).length = n := by
      rw [listGetRowInt_eq_getElem Amat i.val (by omega)]
      exact hArows _ (List.getElem_mem _)
    have hspec := rowResidualBoundSq_spec (listGetRowInt Amat i.val) fCenter (fun j => Φ z₀ j - yStar j)
      hrow_len hfLen (fun j => by
        have hm := hCenterMem j
        rwa [← pGet_eq_getElem fCenter j.val (by omega)])
    have hlhs : (A *ᵥ (Φ z₀ - yStar)) i =
        ∑ j : Fin n, (((listGetRowInt Amat i.val)[j.val]'(by omega) : ℝ) / U224R) * (Φ z₀ j - yStar j) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, A]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [listGetInt_eq_getElem _ j.val (by omega)]
    rw [hlhs]
    have h2R : (rowResidualBoundSq (listGetRowInt Amat i.val) fCenter : ℝ) * (etaDen : ℝ) ≤
        (etaNum : ℝ) * (listGetInt wtInt i.val : ℝ) := by exact_mod_cast h2
    have hed : (0 : ℝ) < (etaDen : ℝ) := by exact_mod_cast hetaDen
    have hu2 : (0 : ℝ) < U224R * U224R := mul_pos U224R_pos U224R_pos
    have hne_s : wtScale ≠ 0 := ne_of_gt hwtScale
    have hne_d : (etaDen : ℝ) ≠ 0 := ne_of_gt hed
    have hne_u2 : U224R * U224R ≠ 0 := ne_of_gt hu2
    dsimp [η, wt]
    calc |∑ j : Fin n, (((listGetRowInt Amat i.val)[j.val]'(by omega) : ℝ) / U224R) * (Φ z₀ j - yStar j)|
        ≤ (rowResidualBoundSq (listGetRowInt Amat i.val) fCenter : ℝ) / (U224R * U224R) := hspec
      _ ≤ (etaNum : ℝ) / ((etaDen : ℝ) * (U224R * U224R)) * (listGetInt wtInt i.val : ℝ) := by
          rw [div_le_iff₀ hu2]
          have : (rowResidualBoundSq (listGetRowInt Amat i.val) fCenter : ℝ) ≤
              (etaNum : ℝ) * (listGetInt wtInt i.val : ℝ) / (etaDen : ℝ) :=
            (le_div_iff₀ hed).mpr h2R
          calc (rowResidualBoundSq (listGetRowInt Amat i.val) fCenter : ℝ)
              ≤ (etaNum : ℝ) * (listGetInt wtInt i.val : ℝ) / (etaDen : ℝ) := this
            _ = (etaNum : ℝ) / ((etaDen : ℝ) * (U224R * U224R)) * (listGetInt wtInt i.val : ℝ) * (U224R * U224R) := by
                field_simp [hne_d, ne_of_gt U224R_pos]
      _ = (etaNum : ℝ) / ((etaDen : ℝ) * (U224R * U224R)) * wtScale * ((listGetInt wtInt i.val : ℝ) / wtScale) := by
          field_simp [hne_s]
  have hDef : ∀ z : VecN n, (∀ i, |z i - z₀ i| ≤ R * wt i) → ∀ i : Fin n,
      ∑ k : Fin n,
        |(if i = k then (1 : ℝ) else 0) -
          ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p| * wt k ≤ c * wt i := by
    intro z hz i
    have h := hRowOk i
    unfold checkWeightedRow224 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h3 := h.2
    have hrow_len : (listGetRowInt Amat i.val).length = n := by
      rw [listGetRowInt_eq_getElem Amat i.val (by omega)]
      exact hArows _ (List.getElem_mem _)
    have hw_all_nonneg : ∀ w ∈ wtInt, (0 : Int) ≤ w := by
      intro w hw
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
      have hi' : idx < n := by omega
      have hpos := hwt_pos_int ⟨idx, hi'⟩
      rw [listGetInt_eq_getElem wtInt idx (by omega)] at hpos
      omega
    let Jreal : ℕ → Fin n → ℝ := fun k p =>
      if hk : k < n then (fderiv ℝ Φ z (Pi.single ⟨k, hk⟩ 1)) p else 0
    have hspec := rowWeightedDefectBoundSq_go_spec i.val 0 (listGetRowInt Amat i.val) jacCols wtInt 0 n Jreal
      hrow_len (by omega) hJcols hw_all_nonneg (by
        intro t ht p
        have ht' : t < n := by omega
        have hm := hJacMem z hz ⟨t, ht'⟩ p
        have hcol_eq : listGetRowB224 jacCols t = jacCols[t] := listGetRowB224_eq_getElem jacCols t ht
        rw [hcol_eq] at hm
        have hcol_len : (jacCols[t]).length = n := hJcols _ (List.getElem_mem ht)
        rw [pGet_eq_getElem (jacCols[t]) p.val (by omega)] at hm
        simpa [Jreal, ht'] using hm)
    simp only [Int.cast_zero, zero_div, zero_add] at hspec
    have hsum_eq :
        (∑ k : Fin n,
          |(if i = k then (1 : ℝ) else 0) -
            ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p| * wt k) =
        (∑ t : Fin jacCols.length,
          |(if i.val = t.val then (1 : ℝ) else 0) -
            ∑ p : Fin n, (((listGetRowInt Amat i.val)[p.val]'(by omega) : ℝ) / U224R) * Jreal t.val p| *
            (wtInt[t.val]'(by omega) : ℝ)) / wtScale := by
      rw [Finset.sum_div]
      have hcast := fin_sum_cast hJlen.symm (fun k =>
        if hk : k < wtInt.length then
          |(if i.val = k then (1 : ℝ) else 0) -
            ∑ p : Fin n, (((listGetRowInt Amat i.val)[p.val]'(by omega) : ℝ) / U224R) * Jreal k p| *
            (wtInt[k] : ℝ) / wtScale
        else 0)
      calc (∑ k : Fin n, |(if i = k then (1 : ℝ) else 0) -
              ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p| * wt k)
          = ∑ k : Fin n, (if hk : k.val < wtInt.length then
              |(if i.val = k.val then (1 : ℝ) else 0) -
                ∑ p : Fin n, (((listGetRowInt Amat i.val)[p.val]'(by omega) : ℝ) / U224R) * Jreal k.val p| *
                (wtInt[k.val] : ℝ) / wtScale else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk : k.val < wtInt.length := by omega
            simp only [hk, ↓reduceDIte]
            have hite : (if i = k then (1 : ℝ) else 0) = (if i.val = k.val then (1 : ℝ) else 0) := by
              by_cases h' : i = k
              · subst h'; simp
              · have hne : i.val ≠ k.val := fun heq => h' (Fin.ext heq)
                simp [h', hne]
            have hinner : (∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p) =
                ∑ p : Fin n, (((listGetRowInt Amat i.val)[p.val]'(by omega) : ℝ) / U224R) * Jreal k.val p := by
              refine Finset.sum_congr rfl fun p _ => ?_
              dsimp [A, Jreal]
              rw [listGetInt_eq_getElem (listGetRowInt Amat i.val) p.val (by omega)]
              simp [k.isLt]
            rw [hite, hinner]
            dsimp [wt]
            rw [listGetInt_eq_getElem wtInt k.val hk, mul_div_assoc]
        _ = ∑ t : Fin jacCols.length, (if hk : t.val < wtInt.length then
              |(if i.val = t.val then (1 : ℝ) else 0) -
                ∑ p : Fin n, (((listGetRowInt Amat i.val)[p.val]'(by omega) : ℝ) / U224R) * Jreal t.val p| *
                (wtInt[t.val] : ℝ) / wtScale else 0) := hcast
        _ = ∑ t : Fin jacCols.length,
              |(if i.val = t.val then (1 : ℝ) else 0) -
                ∑ p : Fin n, (((listGetRowInt Amat i.val)[p.val]'(by omega) : ℝ) / U224R) * Jreal t.val p| *
                (wtInt[t.val]'(by omega) : ℝ) / wtScale := by
            refine Finset.sum_congr rfl fun t _ => by simp [show t.val < wtInt.length by omega]
    rw [hsum_eq]
    have h3R : (rowWeightedDefectBoundSq i.val (listGetRowInt Amat i.val) jacCols wtInt : ℝ) * (defDen : ℝ) ≤
        (defNum : ℝ) * (listGetInt wtInt i.val : ℝ) := by exact_mod_cast h3
    have hdd : (0 : ℝ) < (defDen : ℝ) := by exact_mod_cast hdefDen
    have hu2 : (0 : ℝ) < U224R * U224R := mul_pos U224R_pos U224R_pos
    have hne_d : (defDen : ℝ) ≠ 0 := ne_of_gt hdd
    have hne_u2 : U224R * U224R ≠ 0 := ne_of_gt hu2
    have hspec' :
        (∑ t : Fin jacCols.length,
          |(if i.val = t.val then (1 : ℝ) else 0) -
            ∑ p : Fin n, (((listGetRowInt Amat i.val)[p.val]'(by omega) : ℝ) / U224R) * Jreal t.val p| *
            (wtInt[t.val]'(by omega) : ℝ)) ≤
        (rowWeightedDefectBoundSq i.val (listGetRowInt Amat i.val) jacCols wtInt : ℝ) / (U224R * U224R) := by
      simpa [rowWeightedDefectBoundSq] using hspec
    dsimp [c, wt]
    have hdiv_le :
        (rowWeightedDefectBoundSq i.val (listGetRowInt Amat i.val) jacCols wtInt : ℝ) / (U224R * U224R) ≤
        (defNum : ℝ) / ((defDen : ℝ) * (U224R * U224R)) * (listGetInt wtInt i.val : ℝ) := by
      rw [div_le_iff₀ hu2]
      have : (rowWeightedDefectBoundSq i.val (listGetRowInt Amat i.val) jacCols wtInt : ℝ) ≤
          (defNum : ℝ) * (listGetInt wtInt i.val : ℝ) / (defDen : ℝ) :=
        (le_div_iff₀ hdd).mpr h3R
      calc (rowWeightedDefectBoundSq i.val (listGetRowInt Amat i.val) jacCols wtInt : ℝ)
          ≤ (defNum : ℝ) * (listGetInt wtInt i.val : ℝ) / (defDen : ℝ) := this
        _ = (defNum : ℝ) / ((defDen : ℝ) * (U224R * U224R)) * (listGetInt wtInt i.val : ℝ) * (U224R * U224R) := by
            field_simp [hne_d, ne_of_gt U224R_pos]
    have htot := hspec'.trans hdiv_le
    calc _ / wtScale
        ≤ ((defNum : ℝ) / ((defDen : ℝ) * (U224R * U224R)) * (listGetInt wtInt i.val : ℝ)) / wtScale :=
          div_le_div_of_nonneg_right htot hwtScale.le
      _ = (defNum : ℝ) / ((defDen : ℝ) * (U224R * U224R)) * ((listGetInt wtInt i.val : ℝ) / wtScale) := by
          rw [mul_div_assoc]
  exact @Ch6Upper.BoxInverse.weighted_box_analytic_inverse n
    z₀ yStar wt hwt_pos Φ A R c η M ρ hR hc0 hc1 hη0 hM0 hρ hbudget hAn hA_norm hRes hDef

end Ch6Upper.Dyadic224
