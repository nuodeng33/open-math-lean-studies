module

public import Ch6Upper.CubicLineTails
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The four coefficients of degrees 0, 1, 2 and 4 are readout weights.
Changing those slots leaves the preceding gates, including κ, unchanged. -/
@[expose] public section
namespace Ch6Upper.CubicLine.FreeRows
open Polynomial MultiplicationBudget Ch6Upper.Dyadic224
noncomputable section

def adjust {n : ℕ} (slot : Fin n → Option (Fin n)) (z d : VecN n) : VecN n :=
  fun i => match slot i with
    | some j => z i + d j
    | none => z i

def slot6 (i : Fin 31) : Option (Fin 31) :=
  if i.val = 27 then some 4 else if i.val = 28 then some 2 else
  if i.val = 29 then some 1 else if i.val = 30 then some 0 else none

def slot7 (i : Fin 43) : Option (Fin 43) :=
  if i.val = 39 then some 4 else if i.val = 40 then some 2 else
  if i.val = 41 then some 1 else if i.val = 42 then some 0 else none

def slot8 (i : Fin 55) : Option (Fin 55) :=
  if i.val = 46 then some 1 else if i.val = 47 then some 2 else
  if i.val = 48 then some 4 else if i.val = 54 then some 0 else none

def low (a b c d : ℝ) : ℝ[X] := C a * X ^ 4 + C b * X ^ 2 + C c * X + C d

private theorem lastFour (p : ℝ[X]) (a b c d u v w t : ℝ) :
    p + C (a+u)*X^4 + C (b+v)*X^2 + C (c+w)*X + C (d+t) =
    p + C a*X^4 + C b*X^2 + C c*X + C d + low u v w t := by
  simp only [low, map_add]
  ring

private theorem lastEight (p q r s h k : ℝ[X]) (a b c d u v w t : ℝ) :
    p + C (c+w)*X + C (b+v)*X^2 + C (a+u)*X^4 + q + r + s + h + k + C (d+t) =
    p + C c*X + C b*X^2 + C a*X^4 + q + r + s + h + k + C d + low u v w t := by
  simp only [low, map_add]
  ring

theorem read6 (z d : VecN 31) :
    cubic6Poly (adjust slot6 z d) = cubic6Poly z + low (d 4) (d 2) (d 1) (d 0) := by
  exact lastFour _ (z 27) (z 28) (z 29) (z 30) (d 4) (d 2) (d 1) (d 0)

theorem read7 (z d : VecN 43) :
    cubic7Poly (adjust slot7 z d) = cubic7Poly z + low (d 4) (d 2) (d 1) (d 0) := by
  exact lastFour _ (z 39) (z 40) (z 41) (z 42) (d 4) (d 2) (d 1) (d 0)

theorem read8 (z d : VecN 55) :
    cubic8Poly (adjust slot8 z d) = cubic8Poly z + low (d 4) (d 2) (d 1) (d 0) := by
  exact lastEight _ _ _ _ _ _ (z 48) (z 47) (z 46) (z 54) (d 4) (d 2) (d 1) (d 0)

theorem kappa7 (z d : VecN 43) : adjust slot7 z d 23 = z 23 := rfl
theorem kappa8 (z d : VecN 55) : adjust slot8 z d 23 = z 23 := rfl

def trim {n : ℕ} (d : VecN n) : VecN n :=
  fun i => if i.val = 3 ∨ 5 ≤ i.val then d i else 0

lemma low_eq {n : ℕ} (h : 4 < n) (d : VecN n) (i : Fin n) :
    (low (d ⟨4,h⟩) (d ⟨2,by omega⟩) (d ⟨1,by omega⟩) (d ⟨0,by omega⟩)).coeff i.val =
    d i - trim d i := by
  rcases i with ⟨j,hj⟩
  by_cases hj' : j < 5
  · interval_cases j <;> simp [low, trim, coeff_C_mul, coeff_X_pow, coeff_C]
  · have h5 : 5 ≤ j := by omega
    simp [low, trim, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, h5,
      show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 4 by omega]

lemma analytic_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → VecN n} {x : E}
    (hf : ∀ i : Fin n, AnalyticAt ℝ (fun w => f w i) x) : AnalyticAt ℝ f x := by
  have heq : f = fun w => ∑ i : Fin n, (f w i) • (Pi.single i (1 : ℝ) : VecN n) := by
    funext w; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ => (hf i).smul analyticAt_const

theorem analytic_trim {n : ℕ} (y : VecN n) : AnalyticAt ℝ trim y := by
  apply analytic_coords
  intro i
  by_cases h : i.val = 3 ∨ 5 ≤ i.val
  · simp only [trim,h,ite_true]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt y
  · simp only [trim,h,ite_false]
    exact analyticAt_const

theorem analytic_adjust {n : ℕ} (slot : Fin n → Option (Fin n)) {z : VecN n → VecN n}
    {y : VecN n} (hz : AnalyticAt ℝ z y) :
    AnalyticAt ℝ (fun d => adjust slot (z d) d) y := by
  apply analytic_coords
  intro i
  have hi : AnalyticAt ℝ (fun d => z d i) y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt (z y)).comp hz
  cases h : slot i with
  | none => simp only [adjust,h]; exact hi
  | some j =>
    simp only [adjust,h]
    exact hi.add ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).analyticAt y)



set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def WideBox {n : ℕ} (m : ℕ) (poly : VecN n → ℝ[X]) (F : VecN n → VecN n)
    (guard : VecN n → Prop) : Prop :=
  ∃ ψ : VecN n → VecN n, ∀ y : VecN n, (∀ i, |trim y i| ≤ rhoCubic) →
    F (ψ y) = y ∧ AnalyticAt ℝ ψ y ∧ Function.Bijective (fderiv ℝ F (ψ y)) ∧
    guard (ψ y) ∧ Computes (inputs ℝ) m (poly (ψ y))

theorem restore {n m : ℕ} (hn : 4 < n) (poly : VecN n → ℝ[X]) (F : VecN n → VecN n)
    (guard : VecN n → Prop) (slot : Fin n → Option (Fin n))
    (hF : ∀ z i, F z i = (poly z).coeff i.val - (if i.val = 3 then 1 else 0))
    (hread : ∀ z d, poly (adjust slot z d) = poly z +
      low (d ⟨4,hn⟩) (d ⟨2,by omega⟩) (d ⟨1,by omega⟩) (d ⟨0,by omega⟩))
    (hguard : ∀ z d, guard z → guard (adjust slot z d))
    (hcompute : ∀ z, guard z → Computes (inputs ℝ) m (poly z))
    (ψ : VecN n → VecN n)
    (hinv : ∀ y : VecN n, (∀ i, |y i| ≤ rhoCubic) →
      F (ψ y) = y ∧ AnalyticAt ℝ ψ y ∧ Function.Bijective (fderiv ℝ F (ψ y)) ∧ guard (ψ y)) :
    WideBox m poly F guard := by
  have formula (z d : VecN n) : F (adjust slot z d) = F z + (d - trim d) := by
    funext i
    rw [Pi.add_apply, Pi.sub_apply, hF, hF, hread, coeff_add, low_eq]
    ring
  have shift (z d : VecN n) : adjust slot z d = z + adjust slot 0 d := by
    funext i
    cases h : slot i <;> simp [adjust,h]
  have deriv (z d : VecN n) :
      fderiv ℝ F (adjust slot z d) = fderiv ℝ F z := by
    have eq : (fun w => F (w + adjust slot 0 d)) = (fun w => F w + (d - trim d)) := by
      funext w
      rw [← shift, formula]
    rw [shift, ← fderiv_comp_add_right, eq, fderiv_add_const]
  refine ⟨fun y => adjust slot (ψ (trim y)) y, fun y hy => ?_⟩
  obtain ⟨he,ha,hb,hg⟩ := hinv (trim y) hy
  have hg' := hguard _ y hg
  refine ⟨?_, analytic_adjust slot (z := fun u => ψ (trim u)) (ha.comp (analytic_trim y)),
    ?_, hg', hcompute _ hg'⟩
  · rw [formula, he, add_comm, sub_add_cancel]
  · rw [deriv]
    exact hb

theorem box6 : WideBox 6 cubic6Poly cubic6Map (fun _ => True) := by
  obtain ⟨ψ,hψ⟩ := cubic6_analytic_inverse
  apply restore (n := 31) (m := 6) (by decide) cubic6Poly cubic6Map (fun _ => True) slot6 (by intros; simp [cubic6Map, coeff_X_pow]) read6
    (fun _ _ _ => trivial) (fun z _ => cubic6Poly_computes z) ψ
  intro y hy
  obtain ⟨_,h,a,b,_⟩ := hψ y hy
  exact ⟨h,a,b,trivial⟩

theorem box7 : WideBox 7 cubic7Poly cubic7Map (fun z => 3 < z 23) := by
  obtain ⟨ψ,hψ⟩ := cubic7_analytic_inverse
  apply restore (n := 43) (m := 7) (by decide) cubic7Poly cubic7Map (fun z => 3 < z 23) slot7 (by intros; simp [cubic7Map, coeff_X_pow]) read7
    (fun _ _ h => h)
    (fun z h => cubic7Poly_computes z (lt_trans (by norm_num : (0:ℝ) < 3) h)) ψ
  intro y hy
  obtain ⟨_,h,a,b,k,_⟩ := hψ y hy
  exact ⟨h,a,b,by simpa using k⟩

theorem box8 : WideBox 8 cubic8Poly cubic8Map (fun z => 1 / 8 < z 23) := by
  obtain ⟨ψ,hψ⟩ := cubic8_analytic_inverse
  apply restore (n := 55) (m := 8) (by decide) cubic8Poly cubic8Map (fun z => 1 / 8 < z 23) slot8 (by intros; simp [cubic8Map, coeff_X_pow]) read8
    (fun _ _ h => h)
    (fun z h => cubic8Poly_computes z (lt_trans (by norm_num : (0:ℝ) < 1 / 8) h)) ψ
  intro y hy
  obtain ⟨_,h,a,b,k,_⟩ := hψ y hy
  exact ⟨h,a,b,k⟩


/- The coefficient, centering and scale estimates below are adapted from
Ch6Upper.CubicLineTails. The inverse now records the actual parameters, their
Jacobian and guard. Only coefficients of degree at least five are bounded. -/

private lemma coeff_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

private lemma comp_C_mul_X_coeff (P : ℝ[X]) (s : ℝ) (k : ℕ) :
    (P.comp (C s * X)).coeff k = P.coeff k * s ^ k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, coeff_finset_sum_eq]
  have hterm : ∀ i ∈ P.support, (C (P.coeff i) * (C s * X) ^ i).coeff k =
      if k = i then P.coeff i * s ^ i else 0 := by
    intro i _
    rw [mul_pow, ← C_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases hki : k = i <;> simp [hki]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Ne.symm hik]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hk, zero_mul]
    intro i hi
    have hne : k ≠ i := fun h => hk (h ▸ hi)
    simp [hne]

/-- Helper: `(P.comp (X + C t)).coeff (r - 1) = P.coeff (r - 1) + r * P.coeff r * t` for `natDegree = r`. -/
private lemma comp_X_add_C_coeff_pred {r : ℕ} (hr : 1 ≤ r) (P : ℝ[X]) (hdeg : P.natDegree = r) (t : ℝ) :
    (P.comp (X + C t)).coeff (r - 1) = P.coeff (r - 1) + (r : ℝ) * P.coeff r * t := by
  have hlead : P.coeff r ≠ 0 := by
    rw [← hdeg]; exact leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, natDegree_zero] at hdeg; omega)
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, coeff_finset_sum_eq]
  have hterm : ∀ k ∈ P.support, (C (P.coeff k) * (X + C t) ^ k).coeff (r - 1) =
      if k = r then P.coeff r * (r : ℝ) * t else if k = r - 1 then P.coeff (r - 1) else 0 := by
    intro k hk
    have hkr : k ≤ r := hdeg ▸ le_natDegree_of_mem_supp k hk
    rw [coeff_C_mul, add_pow, coeff_finset_sum_eq]
    by_cases hkeq : k = r
    · subst k
      simp only [ite_true]
      rw [Finset.sum_eq_single (r - 1)]
      · simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, ite_true]
        have hchoose : (Nat.choose r (r - 1) : ℝ) = (r : ℝ) := by
          rw [Nat.choose_symm (by omega), Nat.choose_one_right]
        rw [show r - (r - 1) = 1 by omega, pow_one, hchoose]; ring
      · intro j _ hne
        simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, show r - 1 ≠ j from Ne.symm hne, ite_false, zero_mul]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · simp only [hkeq, ite_false]
      by_cases hk1 : k = r - 1
      · subst k
        simp only [ite_true]
        rw [Finset.sum_eq_single (r - 1)]
        · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, coeff_X_pow, ite_true]
        · intro j _ hne
          simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, show r - 1 ≠ j from Ne.symm hne, ite_false, zero_mul]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · simp only [hk1, ite_false]
        have h0 : ∑ j ∈ Finset.range (k + 1), (X ^ j * C t ^ (k - j) * (k.choose j : ℝ[X])).coeff (r - 1) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : j < r - 1 := by have := Finset.mem_range.mp hj; omega
          simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, show r - 1 ≠ j by omega, ite_false, zero_mul]
        rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ k ∈ P.support, (if k = r then P.coeff r * (r : ℝ) * t else if k = r - 1 then P.coeff (r - 1) else 0) =
      (∑ k ∈ P.support, if k = r then P.coeff r * (r : ℝ) * t else 0) +
      (∑ k ∈ P.support, if k = r - 1 then P.coeff (r - 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k = r
    · subst k; simp [show r ≠ r - 1 by omega]
    · by_cases h2 : k = r - 1 <;> simp [h1, h2, show r - 1 ≠ r by omega]
  rw [hsplit]
  have hsr : r ∈ P.support := Polynomial.mem_support_iff.mpr hlead
  have hs1 : ∑ k ∈ P.support, (if k = r then P.coeff r * (r : ℝ) * t else 0) = P.coeff r * (r : ℝ) * t := by simp [hsr]
  have hs2 : ∑ k ∈ P.support, (if k = r - 1 then P.coeff (r - 1) else 0) = P.coeff (r - 1) := by
    by_cases hmem : r - 1 ∈ P.support
    · simp [hmem]
    · simp [Polynomial.notMem_support_iff.mp hmem]
  rw [hs1, hs2]; ring

def Centered {r : ℕ} (hr : 4 < r) (m : ℕ)
    (poly : VecN (r - 1) → ℝ[X]) (F : VecN (r - 1) → VecN (r - 1))
    (guard : VecN (r - 1) → Prop) : Prop :=
  ∃ zTail : VecN (r - 1) → VecN (r - 1),
    ∀ y : VecN (r - 1), y ⟨3, by omega⟩ ≠ 0 →
      (∀ i : Fin (r - 1), 5 ≤ i.val →
        |y i| ≤ rhoCubic * |y ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ))) →
      AnalyticAt ℝ zTail y ∧ guard (zTail y) ∧ Function.Bijective (fderiv ℝ F (zTail y)) ∧
      C ((signedOddRoot (r - 3) (y ⟨3, by omega⟩)) ^ r) *
        (poly (zTail y)).comp (C ((signedOddRoot (r - 3) (y ⟨3, by omega⟩))⁻¹) * X) =
        centeredMonicPoly r y ∧
      Computes (inputs ℝ) m (centeredMonicPoly r y)

theorem centered {m r : ℕ} (hr : 4 < r) (hodd : Odd (r - 3))
    (poly : VecN (r - 1) → ℝ[X]) (map : VecN (r - 1) → VecN (r - 1))
    (guard : VecN (r - 1) → Prop)
    (hmap_def : ∀ z i, map z i = (poly z).coeff i.val - (if i.val = 3 then 1 else 0))
    (hcentered : ∀ z, (poly z).natDegree ≤ r ∧ (poly z).coeff r = 1 ∧ (poly z).coeff (r - 1) = 0)
    (hinv : WideBox m poly map guard) : Centered hr m poly map guard := by
  obtain ⟨ψ, hψ⟩ := hinv
  refine ⟨fun y => ψ (scaledCubicTarget r hr y), fun y hy3 heq7 => ?_⟩
  have h3 : trim y ⟨3, by omega⟩ = y ⟨3, by omega⟩ := by simp [trim]
  have hscaled : trim (scaledCubicTarget r hr y) = scaledCubicTarget r hr (trim y) := by
    funext i
    by_cases h : i.val = 3
    · simp [trim,scaledCubicTarget,h]
    · by_cases k : 5 ≤ i.val <;> simp [trim,scaledCubicTarget,h,k]
  have hbd : ∀ i, |trim (scaledCubicTarget r hr y) i| ≤ rhoCubic := by
    rw [hscaled]
    apply scaledCubicTarget_bound hr hodd (by rwa [h3])
    intro i hi
    rw [h3]
    by_cases k : 5 ≤ i.val
    · simpa [trim,k] using heq7 i k
    · simp only [trim,hi,k,or_self,ite_false,abs_zero]
      exact mul_nonneg rhoCubic_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨hmap, hψ_an, hb, hg, hcomp⟩ := hψ (scaledCubicTarget r hr y) hbd
  set s := signedOddRoot (r - 3) (y ⟨3, by omega⟩)
  have hs0 : s ≠ 0 := signedOddRoot_ne_zero hy3
  have hpoly_eq : C (s ^ r) * (poly (ψ (scaledCubicTarget r hr y))).comp (C s⁻¹ * X) =
      centeredMonicPoly r y := by
    ext k
    rw [coeff_C_mul, comp_C_mul_X_coeff]
    by_cases hk : k < r - 1
    · rw [centeredMonicPoly_coeff_lt y hk]
      have hmk := congrFun hmap ⟨k, hk⟩
      rw [hmap_def] at hmk
      dsimp only [scaledCubicTarget] at hmk
      have hpc : (poly (ψ (scaledCubicTarget r hr y))).coeff k =
          y ⟨k, hk⟩ * s ^ (k : ℤ) / s ^ (r : ℤ) := by linarith
      rw [hpc, zpow_natCast, zpow_natCast, inv_pow]
      have hsr : s ^ r ≠ 0 := pow_ne_zero r hs0
      have hsk : s ^ k ≠ 0 := pow_ne_zero k hs0
      field_simp [hsr, hsk]
    · by_cases hk1 : k = r - 1
      · subst hk1
        rw [centeredMonicPoly_coeff_pred (by omega) y, (hcentered _).2.2]
        ring
      · by_cases hk2 : k = r
        · subst k
          rw [centeredMonicPoly_coeff_top y, (hcentered _).2.1, one_mul, inv_pow]
          exact mul_inv_cancel₀ (pow_ne_zero r hs0)
        · have hgt : r < k := by omega
          have h1 : (poly (ψ (scaledCubicTarget r hr y))).coeff k = 0 :=
            coeff_eq_zero_of_natDegree_lt ((hcentered _).1.trans_lt hgt)
          have h2 : (centeredMonicPoly r y).coeff k = 0 :=
            coeff_eq_zero_of_natDegree_lt ((centeredMonicPoly_natDegree y).symm ▸ hgt)
          rw [h1, h2]; ring
  refine ⟨hψ_an.comp (scaledCubicTarget_analyticAt hr hy3), hg, hb, hpoly_eq, ?_⟩
  rw [← hpoly_eq]
  have h0 : C s⁻¹ * X = C s⁻¹ * X + C 0 := by simp
  rw [h0]
  exact computes_affine_comp hcomp

/-- One positive bound works on both tails. The analytic parameter vector
and the signed scale in the conclusion realize the polynomial itself. -/
def TwoTails (r m : ℕ) (poly : VecN (r - 1) → ℝ[X])
    (F : VecN (r - 1) → VecN (r - 1)) (guard : VecN (r - 1) → Prop) : Prop :=
  ∀ P : ℝ[X], P.natDegree = r →
    ∃ M : ℝ, 0 < M ∧ ∃ a t : ℝ, a ≠ 0 ∧ ∃ (sLine : ℝ → ℝ) (zLine : ℝ → VecN (r - 1)),
    ∀ c : ℝ, M ≤ |c| →
      sLine c ≠ 0 ∧ AnalyticAt ℝ sLine c ∧ AnalyticAt ℝ zLine c ∧ guard (zLine c) ∧
      Function.Bijective (fderiv ℝ F (zLine c)) ∧
      C a * (C ((sLine c)^r) * (poly (zLine c)).comp (C (sLine c)⁻¹ * X)).comp (X+C (-t)) =
        P + C c * X ^ 3 ∧
      Computes (inputs ℝ) m (P + C c * X ^ 3)

theorem tails {r m : ℕ} {hr : 4 < r} {poly : VecN (r - 1) → ℝ[X]}
    {F : VecN (r - 1) → VecN (r - 1)} {guard : VecN (r - 1) → Prop}
    (proved : Centered hr m poly F guard) : TwoTails r m poly F guard := by
  obtain ⟨zTail,hzTail⟩ := proved
  intro P hdeg
  have hlead : P.coeff r ≠ 0 := by
    rw [← hdeg]; exact leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, natDegree_zero] at hdeg; omega)
  let a : ℝ := P.coeff r
  let t : ℝ := -P.coeff (r - 1) / ((r : ℝ) * a)
  let Q : ℝ[X] := C a⁻¹ * P.comp (X + C t)
  have hQ_deg : Q.natDegree ≤ r := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
  have hQ_top : Q.coeff r = 1 := by
    dsimp only [Q]
    rw [coeff_C_mul]
    have h1 : (P.comp (X + C t)).natDegree = r := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
    have h2 : (P.comp (X + C t)).leadingCoeff = P.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
        leadingCoeff_X_add_C, one_pow, mul_one]
    have hcomp_top : (P.comp (X + C t)).coeff r = P.coeff r := by
      calc (P.comp (X + C t)).coeff r
          = (P.comp (X + C t)).coeff (P.comp (X + C t)).natDegree := by rw [h1]
        _ = (P.comp (X + C t)).leadingCoeff := rfl
        _ = P.leadingCoeff := h2
        _ = P.coeff P.natDegree := rfl
        _ = P.coeff r := by rw [hdeg]
    rw [hcomp_top, inv_mul_cancel₀ hlead]
  have hQ_pred : Q.coeff (r - 1) = 0 := by
    dsimp only [Q]
    rw [coeff_C_mul, comp_X_add_C_coeff_pred (by omega) P hdeg t]
    dsimp only [t, a]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hlead, hr0]
    ring
  let yLine : ℝ → VecN (r - 1) := fun c i =>
    Q.coeff i.val + (c / a) * ((X + C t : ℝ[X]) ^ 3).coeff i.val
  have hyLine_an : ∀ c : ℝ, AnalyticAt ℝ yLine c := fun c =>
    analytic_coords fun i =>
      analyticAt_const.add ((analyticAt_id.div analyticAt_const hlead).mul analyticAt_const)
  have hyLine_poly : ∀ c : ℝ, centeredMonicPoly r (yLine c) = Q + C (c / a) * (X + C t) ^ 3 := by
    intro c
    ext k
    have h3deg : ((X + C t : ℝ[X]) ^ 3).natDegree ≤ 3 := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    by_cases hk : k < r - 1
    · rw [centeredMonicPoly_coeff_lt _ hk, coeff_add]; dsimp only [yLine, Q]; rw [coeff_C_mul, coeff_C_mul]
    · by_cases hk1 : k = r - 1
      · subst hk1
        rw [centeredMonicPoly_coeff_pred (by omega), coeff_add, hQ_pred, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (h3deg.trans_lt (by omega)), mul_zero, add_zero]
      · by_cases hk2 : k = r
        · subst hk2
          rw [centeredMonicPoly_coeff_top, coeff_add, hQ_top, coeff_C_mul,
            coeff_eq_zero_of_natDegree_lt (h3deg.trans_lt (by omega)), mul_zero, add_zero]
        · have hgt : r < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt ((centeredMonicPoly_natDegree _).symm ▸ hgt),
            coeff_add, coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hgt), coeff_C_mul,
            coeff_eq_zero_of_natDegree_lt (h3deg.trans_lt (by omega)), mul_zero, add_zero]
  have hyLine_3 : ∀ c : ℝ, yLine c ⟨3, by omega⟩ = Q.coeff 3 + c / a := fun c => by
    dsimp only [yLine]
    have h3 : ((X + C t : ℝ[X]) ^ 3).coeff 3 = 1 := by
      have hdeg3 : ((X + C t : ℝ[X]) ^ 3).natDegree = 3 := by
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
      have hlc3 : ((X + C t : ℝ[X]) ^ 3).leadingCoeff = 1 := by
        rw [leadingCoeff_pow, leadingCoeff_X_add_C, one_pow]
      calc ((X + C t : ℝ[X]) ^ 3).coeff 3
          = ((X + C t : ℝ[X]) ^ 3).coeff ((X + C t : ℝ[X]) ^ 3).natDegree := by rw [hdeg3]
        _ = ((X + C t : ℝ[X]) ^ 3).leadingCoeff := rfl
        _ = 1 := hlc3
    rw [h3, mul_one]
  let Bmax : ℝ := 1 + ∑ i : Fin (r - 1), (|Q.coeff i.val| + |((X + C t : ℝ[X]) ^ 3).coeff i.val|)
  have hBmax_pos : 0 < Bmax := by
    dsimp only [Bmax]
    have : 0 ≤ ∑ i : Fin (r - 1), (|Q.coeff i.val| + |((X + C t : ℝ[X]) ^ 3).coeff i.val|) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have h4B_nn : 0 ≤ 4 * Bmax / rhoCubic := div_nonneg (by linarith) rhoCubic_pos.le
  let K : ℝ := max (2 * |Q.coeff 3| + 2) ((8 * Bmax / rhoCubic) ^ (r - 3) + 2)
  let M : ℝ := |a| * K
  have hK_gt : 2 ≤ K := (show 2 ≤ 2 * |Q.coeff 3| + 2 by linarith [abs_nonneg (Q.coeff 3)]).trans (le_max_left _ _)
  have hM_pos : 0 < M := mul_pos (abs_pos.mpr hlead) (by linarith)
  let sLine : ℝ → ℝ := fun c => signedOddRoot (r - 3) (yLine c ⟨3, by omega⟩)
  refine ⟨M, hM_pos, a, t, hlead, sLine, fun c => zTail (yLine c), fun c hc => ?_⟩
  have hca : K ≤ |c / a| := by
    rw [abs_div, le_div_iff₀ (abs_pos.mpr hlead)]
    linarith [hc]
  have hy3_lb : |c / a| / 2 ≤ |yLine c ⟨3, by omega⟩| := by
    rw [hyLine_3]
    have hq3 : |Q.coeff 3| ≤ |c / a| / 2 := by
      have : 2 * |Q.coeff 3| + 2 ≤ K := le_max_left _ _
      linarith
    have htri := abs_sub_abs_le_abs_sub (c / a) (-Q.coeff 3)
    rw [sub_neg_eq_add, abs_neg, add_comm] at htri
    linarith
  have hy3_ge1 : 1 ≤ |yLine c ⟨3, by omega⟩| := by linarith
  have hy3_ne : yLine c ⟨3, by omega⟩ ≠ 0 := abs_pos.mp (by linarith)
  have hbig4 : 4 * Bmax / rhoCubic ≤ |yLine c ⟨3, by omega⟩| ^ ((1 : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
    have h1 : (8 * Bmax / rhoCubic) ^ (r - 3) ≤ |c / a| := by
      have : (8 * Bmax / rhoCubic) ^ (r - 3) + 2 ≤ K := le_max_right _ _
      linarith
    have h2 : (4 * Bmax / rhoCubic) ^ (r - 3) ≤ |yLine c ⟨3, by omega⟩| := by
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (r - 3) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (r - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : 2 * (4 * Bmax / rhoCubic) ^ (r - 3) ≤ (8 * Bmax / rhoCubic) ^ (r - 3) := by
        have h8 : 8 * Bmax / rhoCubic = 2 * (4 * Bmax / rhoCubic) := by ring
        rw [h8, mul_pow]
        exact mul_le_mul_of_nonneg_right h2pow (pow_nonneg h4B_nn _)
      linarith
    have hr3_pos : (0 : ℝ) < ((r - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : ((4 * Bmax / rhoCubic) ^ (r - 3)) ^ ((1 : ℝ) / ((r - 3 : ℕ) : ℝ)) = 4 * Bmax / rhoCubic := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h4B_nn,
        mul_one_div_cancel hr3_pos.ne', Real.rpow_one]
    rw [← h3]
    exact Real.rpow_le_rpow (pow_nonneg h4B_nn _) h2 (by positivity)
  have high : ∀ i : Fin (r - 1), 5 ≤ i.val →
      |yLine c i| ≤ rhoCubic * |yLine c ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
    intro i hi
    have hcoeff_le : |Q.coeff i.val| + |((X + C t : ℝ[X]) ^ 3).coeff i.val| ≤ Bmax := by
      dsimp only [Bmax]
      have hle := Finset.single_le_sum
        (f := fun j : Fin (r - 1) => |Q.coeff j.val| + |((X + C t : ℝ[X]) ^ 3).coeff j.val|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      linarith
    have hi_gt : 3 < i.val := by omega
    have h30 : ((X + C t : ℝ[X]) ^ 3).coeff i.val = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow, natDegree_X_add_C, mul_one]; exact hi_gt
    have hyi : |yLine c i| ≤ 4 * Bmax := by
      dsimp only [yLine]; rw [h30, mul_zero, add_zero]
      linarith [abs_nonneg (((X + C t : ℝ[X]) ^ 3).coeff i.val), hBmax_pos]
    have hexp : ((1 : ℝ) / ((r - 3 : ℕ) : ℝ)) ≤ ((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have : 1 ≤ r - i.val := by omega
      exact_mod_cast this
    have hrpow_ge := Real.rpow_le_rpow_of_exponent_le hy3_ge1 hexp
    have hmul := mul_le_mul_of_nonneg_left (hbig4.trans hrpow_ge) rhoCubic_pos.le
    rw [mul_div_cancel₀ _ rhoCubic_pos.ne'] at hmul
    exact hyi.trans hmul
  obtain ⟨hzt_an, hg, hb, hzEq, hcomp⟩ := hzTail (yLine c) hy3_ne high
  have h3an : AnalyticAt ℝ (fun d => yLine d ⟨3,by omega⟩) c :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r - 1) => ℝ)
      ⟨3,by omega⟩).analyticAt (yLine c)).comp (hyLine_an c)
  have hs_an : AnalyticAt ℝ sLine c :=
    AnalyticAt.comp (g := signedOddRoot (r - 3)) (f := fun d => yLine d ⟨3,by omega⟩)
      (signedOddRoot_analyticAt hy3_ne) h3an
  have hxt : (X + C t).comp (X + C (-t)) = X := by
    simp only [add_comp, X_comp, C_comp, add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
  have hrecon : P + C c * X ^ 3 = C a * (centeredMonicPoly r (yLine c)).comp (X + C (-t)) := by
    rw [hyLine_poly, add_comp]
    dsimp only [Q]
    rw [mul_comp, C_comp, Polynomial.comp_assoc, hxt, Polynomial.comp_X, mul_comp, C_comp, pow_comp, hxt]
    have hmul1 : C a * (C a⁻¹ * P + C (c / a) * X ^ 3) =
        (C a * C a⁻¹) * P + (C a * C (c / a)) * X ^ 3 := by ring
    rw [hmul1, ← map_mul, ← map_mul, mul_inv_cancel₀ hlead, mul_div_cancel₀ _ hlead, map_one, one_mul]
  refine ⟨signedOddRoot_ne_zero hy3_ne,hs_an,hzt_an.comp (hyLine_an c),hg,hb,?_,?_⟩
  · dsimp only [sLine]
    rw [hzEq, ← hrecon]
  rw [hrecon]
  have h1 : X + C (-t) = C 1 * X + C (-t) := by simp
  rw [h1]
  exact computes_affine_comp hcomp

theorem cubic6_four_free :
    Centered (r := 32) (by decide) 6 cubic6Poly cubic6Map (fun _ => True) :=
  centered (r := 32) (by decide) ⟨14, by omega⟩ cubic6Poly cubic6Map
    (fun _ => True) (by intros; simp [cubic6Map, coeff_X_pow]) cubic6Poly_centered box6

theorem cubic6_two_tails :
    TwoTails 32 6 cubic6Poly cubic6Map (fun _ => True) :=
  tails cubic6_four_free

#print axioms cubic6_four_free
#print axioms cubic6_two_tails

theorem cubic7_four_free :
    Centered (r := 44) (by decide) 7 cubic7Poly cubic7Map (fun z => 3 < z 23) :=
  centered (r := 44) (by decide) ⟨20, by omega⟩ cubic7Poly cubic7Map
    (fun z => 3 < z 23) (by intros; simp [cubic7Map, coeff_X_pow]) cubic7Poly_centered box7

theorem cubic7_two_tails :
    TwoTails 44 7 cubic7Poly cubic7Map (fun z => 3 < z 23) :=
  tails cubic7_four_free

#print axioms cubic7_four_free
#print axioms cubic7_two_tails

theorem cubic8_four_free :
    Centered (r := 56) (by decide) 8 cubic8Poly cubic8Map (fun z => 1 / 8 < z 23) :=
  centered (r := 56) (by decide) ⟨26, by omega⟩ cubic8Poly cubic8Map
    (fun z => 1 / 8 < z 23) (by intros; simp [cubic8Map, coeff_X_pow]) cubic8Poly_centered box8

theorem cubic8_two_tails :
    TwoTails 56 8 cubic8Poly cubic8Map (fun z => 1 / 8 < z 23) :=
  tails cubic8_four_free

#print axioms cubic8_four_free
#print axioms cubic8_two_tails

end
end Ch6Upper.CubicLine.FreeRows
