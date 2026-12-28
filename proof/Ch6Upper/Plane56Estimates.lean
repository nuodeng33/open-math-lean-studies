module
public import Ch6Upper.PolyBallBridge

/-! Refine the weighted inverse certificate in PolyBallBridge. Keep the
    actual preconditioner and all three inequalities so that the inverse
    derivatives can be estimated on a closed sub-box. -/
@[expose] public section
open Polynomial BigOperators
open scoped Matrix
namespace Ch6Upper.Dyadic224
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

theorem inverse_estimates_of_certificate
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
    (∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i, ∑ j, |A i j| ≤ ((normNum : ℝ) / ((normDen : ℝ)*U224R) * wtScale) *
        ((listGetInt wtInt i.val : ℝ) / wtScale)) ∧
      (∀ i : Fin n, |(A *ᵥ (Φ z₀ - yStar)) i| ≤
        ((etaNum : ℝ) / ((etaDen : ℝ)*(U224R*U224R)) * wtScale) *
          ((listGetInt wtInt i.val : ℝ) / wtScale)) ∧
      ∀ z : VecN n, (∀ i, |z i - z₀ i| ≤ R * ((listGetInt wtInt i.val : ℝ) / wtScale)) →
        ∀ i : Fin n, ∑ k : Fin n, |(if i = k then (1 : ℝ) else 0) -
          ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p| *
          ((listGetInt wtInt k.val : ℝ) / wtScale) ≤
          ((defNum : ℝ) / ((defDen : ℝ)*(U224R*U224R))) *
          ((listGetInt wtInt i.val : ℝ) / wtScale)) ∧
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
  refine ⟨⟨A,hA_norm,hRes,hDef⟩,?_⟩
  exact @Ch6Upper.BoxInverse.weighted_box_analytic_inverse n
    z₀ yStar wt hwt_pos Φ A R c η M ρ hR hc0 hc1 hη0 hM0 hρ hbudget hAn hA_norm hRes hDef

#print axioms inverse_estimates_of_certificate
end Ch6Upper.Dyadic224
