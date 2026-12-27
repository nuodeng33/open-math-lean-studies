module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Pure symbolic characteristic-zero elimination toolkit:
1. **Gauss's Lemma Modular Coprimality Theorem** (`int_poly_no_common_charZero_root_of_mod_bezout`):
   Integer polynomials `P, Q ∈ ℤ[X]` whose mod-`p` reductions satisfy a Bézout identity
   `A * P̄ + B * Q̄ = 1` in `(ZMod p)[X]` with `(P.leadingCoeff : ZMod p) ≠ 0` have no common
   root in any characteristic-zero field `E`.
2. **Sylvester Determinant Vanishing Theorem** (`sylvester_det_eval_eq_zero_of_common_root`).
3. **LP Dual Potential Degree Bound** (`natDegree_det_le_of_potentials`).
4. **Hermite Last-Column Modular Determinant Certificate** (`hermite_last_col_det_eq_const_mul`). -/
@[expose] public section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace MultiplicationBudget.BReflection
open Polynomial Matrix
open scoped BigOperators nonZeroDivisors

/-! ### 1. Gauss's Lemma Modular Coprimality Theorem -/

theorem int_poly_no_common_charZero_root_of_mod_bezout
    {p : ℕ} [Fact p.Prime] (P Q : ℤ[X])
    (hP_lc : (P.leadingCoeff : ZMod p) ≠ 0)
    (A B : (ZMod p)[X])
    (hbez : A * P.map (Int.castRingHom (ZMod p)) + B * Q.map (Int.castRingHom (ZMod p)) = 1)
    {E : Type*} [Field E] [CharZero E] (x : E)
    (hPx : (P.map (Int.castRingHom E)).eval x = 0)
    (hQx : (Q.map (Int.castRingHom E)).eval x = 0) :
    False := by
  classical
  have hP_ne : P ≠ 0 := by
    intro h0; simp [h0] at hP_lc
  let PQ : ℚ[X] := P.map (Int.castRingHom ℚ)
  let QQ : ℚ[X] := Q.map (Int.castRingHom ℚ)
  have hPQ_ne : PQ ≠ 0 :=
    Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ)) |>.mpr hP_ne
  let gQ : ℚ[X] := EuclideanDomain.gcd PQ QQ
  have hgQ_ne : gQ ≠ 0 := by
    intro hg0
    exact hPQ_ne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
  -- Evaluate `gQ = PQ * gcdA + QQ * gcdB` in `E` at `x`: `gQ` cannot be a unit in `ℚ[X]`!
  have hmap_Int_Rat_E :
      (algebraMap ℚ E).comp (Int.castRingHom ℚ) = Int.castRingHom E := by
    ext n; simp
  have hPQ_E : (PQ.map (algebraMap ℚ E)).eval x = 0 := by
    simpa [PQ, Polynomial.map_map, hmap_Int_Rat_E] using hPx
  have hQQ_E : (QQ.map (algebraMap ℚ E)).eval x = 0 := by
    simpa [QQ, Polynomial.map_map, hmap_Int_Rat_E] using hQx
  have hgQ_eval_zero : (gQ.map (algebraMap ℚ E)).eval x = 0 := by
    have hgab : gQ = PQ * EuclideanDomain.gcdA PQ QQ + QQ * EuclideanDomain.gcdB PQ QQ :=
      EuclideanDomain.gcd_eq_gcd_ab PQ QQ
    rw [hgab, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hPQ_E, hQQ_E,
      zero_mul, zero_mul, add_zero]
  have hgQ_not_unit : ¬ IsUnit gQ := by
    intro hu
    obtain ⟨u, hu_u, hu_eq⟩ := Polynomial.isUnit_iff.mp hu
    have hu0 : u ≠ 0 := hu_u.ne_zero
    rw [← hu_eq, Polynomial.map_C, Polynomial.eval_C] at hgQ_eval_zero
    exact hu0 ((algebraMap ℚ E).injective (by simpa using hgQ_eval_zero))
  -- Clear denominators of `gQ ∈ ℚ[X]` and extract its primitive part `G₀ ∈ ℤ[X]`!
  let gZ_raw : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ gQ
  let G₀ : ℤ[X] := gZ_raw.primPart
  have hG₀_prim : G₀.IsPrimitive := gZ_raw.isPrimitive_primPart
  have hG₀_not_unit : ¬ IsUnit G₀ := by
    intro hu
    exact hgQ_not_unit (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hgQ_ne hu)
  -- Show `G₀.map (Int.castRingHom ℚ)` divides `gQ` in `ℚ[X]`, hence divides `PQ` and `QQ`!
  obtain ⟨c, hc_mem, hc_eq⟩ := IsLocalization.integerNormalization_spec ℤ⁰ gQ
  have hc_ne : (c : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hc_mem
  have hcQ_ne : ((c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
  have hG₀_dvd_gQ : G₀.map (Int.castRingHom ℚ) ∣ gQ := by
    have hprim_eq := gZ_raw.eq_C_content_mul_primPart
    have hmap_eq := congrArg (Polynomial.map (Int.castRingHom ℚ)) hprim_eq
    rw [Polynomial.map_mul, Polynomial.map_C] at hmap_eq
    -- `hc_eq : algebraMap ℤ ℚ[X] c * gQ = gZ_raw.map (algebraMap ℤ ℚ)` (via `smul`)
    have hsmul : C ((c : ℤ) : ℚ) * gQ = gZ_raw.map (Int.castRingHom ℚ) := by
      have h1 : (c : ℤ) • gQ = gZ_raw.map (algebraMap ℤ ℚ) := hc_eq.symm
      rw [show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl] at h1
      rw [← h1]
      ext n
      simp [ Algebra.smul_def ]
    rw [← hsmul] at hmap_eq
    refine ⟨C (((c : ℤ) : ℚ)⁻¹ * (gZ_raw.content : ℚ)), ?_⟩
    calc gQ = C (((c : ℤ) : ℚ)⁻¹) * (C ((c : ℤ) : ℚ) * gQ) := by
            rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hcQ_ne, C_1, one_mul]
      _ = C (((c : ℤ) : ℚ)⁻¹) * (C (gZ_raw.content : ℚ) * G₀.map (Int.castRingHom ℚ)) := by
            rw [hmap_eq]; simp [G₀]
      _ = G₀.map (Int.castRingHom ℚ) * C (((c : ℤ) : ℚ)⁻¹ * (gZ_raw.content : ℚ)) := by
            rw [← mul_assoc, ← C_mul]; ring
  have hG₀_dvd_P : G₀ ∣ P :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast G₀ P hG₀_prim).mpr
      (hG₀_dvd_gQ.trans (EuclideanDomain.gcd_dvd_left PQ QQ))
  have hG₀_dvd_Q : G₀ ∣ Q :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast G₀ Q hG₀_prim).mpr
      (hG₀_dvd_gQ.trans (EuclideanDomain.gcd_dvd_right PQ QQ))
  -- Since `G₀` is primitive and not a unit in `ℤ[X]`, `0 < G₀.natDegree`!
  have hG₀_deg_pos : 0 < G₀.natDegree := by
    by_contra hle
    have hd0 : G₀.natDegree = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hG₀_prim hG₀_not_unit
    have hu_c : IsUnit (G₀.coeff 0) :=
      Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hG₀_prim (G₀.coeff 0) dvd_rfl
    exact hG₀_not_unit (hu_c.map C)
  -- Since `G₀ ∣ P` and `(P.leadingCoeff : ZMod p) ≠ 0`, `(G₀.leadingCoeff : ZMod p) ≠ 0`!
  rcases hG₀_dvd_P with ⟨R_p, hPR⟩; have hG₀_dvd_P : G₀ ∣ P := ⟨R_p, hPR⟩
  have hlc_mul : P.leadingCoeff = G₀.leadingCoeff * R_p.leadingCoeff := by
    rw [hPR, Polynomial.leadingCoeff_mul]
  have hG₀_lc_mod : (G₀.leadingCoeff : ZMod p) ≠ 0 := by
    intro hz
    apply hP_lc
    rw [hlc_mul, Int.cast_mul, hz, zero_mul]
  let Gbar : (ZMod p)[X] := G₀.map (Int.castRingHom (ZMod p))
  have hGbar_deg : Gbar.natDegree = G₀.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod p)) hG₀_lc_mod
  -- Yet `Gbar ∣ P̄` and `Gbar ∣ Q̄` implies `Gbar ∣ A * P̄ + B * Q̄ = 1` in `(ZMod p)[X]`!
  have hGbar_dvd_P : Gbar ∣ P.map (Int.castRingHom (ZMod p)) :=
    Polynomial.map_dvd (Int.castRingHom (ZMod p)) hG₀_dvd_P
  have hGbar_dvd_Q : Gbar ∣ Q.map (Int.castRingHom (ZMod p)) :=
    Polynomial.map_dvd (Int.castRingHom (ZMod p)) hG₀_dvd_Q
  have hGbar_dvd_one : Gbar ∣ (1 : (ZMod p)[X]) := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hGbar_dvd_P A) (dvd_mul_of_dvd_right hGbar_dvd_Q B)
  have hdeg_le_zero : Gbar.natDegree ≤ (1 : (ZMod p)[X]).natDegree :=
    Polynomial.natDegree_le_of_dvd hGbar_dvd_one one_ne_zero
  rw [Polynomial.natDegree_one, hGbar_deg] at hdeg_le_zero
  omega

/-- Convenient wrapper deducing `(P.leadingCoeff : ZMod p) ≠ 0` directly from
`P.natDegree ≤ D` and `(P.map (Int.castRingHom (ZMod p))).natDegree = D` (with `0 < D` or `P̄ ≠ 0`). -/
theorem int_poly_no_common_charZero_root_of_deg_and_mod_bezout
    {p D : ℕ} [Fact p.Prime] (P Q : ℤ[X])
    (hP_deg_le : P.natDegree ≤ D)
    (hPbar_ne : P.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hPbar_deg : (P.map (Int.castRingHom (ZMod p))).natDegree = D)
    (A B : (ZMod p)[X])
    (hbez : A * P.map (Int.castRingHom (ZMod p)) + B * Q.map (Int.castRingHom (ZMod p)) = 1)
    {E : Type*} [Field E] [CharZero E] (x : E)
    (hPx : (P.map (Int.castRingHom E)).eval x = 0)
    (hQx : (Q.map (Int.castRingHom E)).eval x = 0) :
    False := by
  have hcoeffD_mod : ((P.coeff D : ℤ) : ZMod p) ≠ 0 := by
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hPbar_ne
    rw [Polynomial.leadingCoeff, hPbar_deg, Polynomial.coeff_map, Int.coe_castRingHom] at hlc
    exact hlc
  have hcoeffD : P.coeff D ≠ 0 := by
    intro h0; simp [h0] at hcoeffD_mod
  have hP_deg : P.natDegree = D :=
    le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero hcoeffD)
  have hP_lc : (P.leadingCoeff : ZMod p) ≠ 0 := by
    rwa [Polynomial.leadingCoeff, hP_deg]
  exact int_poly_no_common_charZero_root_of_mod_bezout P Q hP_lc A B hbez x hPx hQx

/-! ### 2. Sylvester Matrix & Common-Root Vanishing Theorem -/

noncomputable def sylvMatrix (m n : ℕ) (a : Fin (m + 1) → ℤ[X]) (b : Fin (n + 1) → ℤ[X]) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℤ[X] :=
  fun i j =>
    if hi : i.val < n then
      if hj : i.val ≤ j.val ∧ j.val ≤ m + i.val then
        a ⟨m + i.val - j.val, by omega⟩
      else 0
    else
      let i' := i.val - n
      if hj : i' ≤ j.val ∧ j.val ≤ n + i' then
        b ⟨n + i' - j.val, by omega⟩
      else 0

theorem sylvester_det_eval_eq_zero_of_common_root
    {m n : ℕ} (hn : 0 < n)
    (a : Fin (m + 1) → ℤ[X]) (b : Fin (n + 1) → ℤ[X])
    {E : Type*} [Field E] (d₀ f₀ : E)
    (ha : (∑ k : Fin (m + 1), ((a k).map (Int.castRingHom E)).eval d₀ * f₀ ^ k.val) = 0)
    (hb : (∑ k : Fin (n + 1), ((b k).map (Int.castRingHom E)).eval d₀ * f₀ ^ k.val) = 0) :
    (((sylvMatrix m n a b).det).map (Int.castRingHom E)).eval d₀ = 0 := by
  let φ : ℤ[X] →+* E := (Polynomial.evalRingHom d₀).comp (Polynomial.mapRingHom (Int.castRingHom E))
  have hdet : (((sylvMatrix m n a b).det).map (Int.castRingHom E)).eval d₀ =
      ((sylvMatrix m n a b).map φ).det := by
    change φ (sylvMatrix m n a b).det = ((sylvMatrix m n a b).map φ).det
    exact φ.map_det (sylvMatrix m n a b)
  rw [hdet]
  let M_E : Matrix (Fin (m + n)) (Fin (m + n)) E := (sylvMatrix m n a b).map φ
  let v : Fin (m + n) → E := fun j => f₀ ^ (m + n - 1 - j.val)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hlast := congrFun hv0 ⟨m + n - 1, by omega⟩
    dsimp [v] at hlast
    rw [Nat.sub_self, pow_zero] at hlast
    exact one_ne_zero hlast
  have hmul : M_E.mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M_E, Matrix.map_apply]
    by_cases hi : i.val < n
    · have hrow : (∑ j : Fin (m + n), φ (sylvMatrix m n a b i j) * v j) =
          f₀ ^ (n - 1 - i.val) *
            (∑ k : Fin (m + 1), ((a k).map (Int.castRingHom E)).eval d₀ * f₀ ^ k.val) := by
        rw [Finset.mul_sum]
        let emb : Fin (m + 1) → Fin (m + n) := fun k => ⟨m + i.val - k.val, by omega⟩
        have hemb_inj : Function.Injective emb := by
          intro k₁ k₂ heq
          have hval : m + i.val - k₁.val = m + i.val - k₂.val := congrArg Fin.val heq
          ext; omega
        symm
        refine Finset.sum_of_injOn emb hemb_inj.injOn (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro j _ hnot
          have hbad : ¬ (i.val ≤ j.val ∧ j.val ≤ m + i.val) := by
            intro hgood
            apply hnot
            exact ⟨⟨m + i.val - j.val, by omega⟩, Finset.mem_univ _, by ext; dsimp [emb]; omega⟩
          dsimp only [sylvMatrix]; split_ifs <;> first | exfalso; omega | simp
        · intro k _
          have hgood : i.val ≤ (emb k).val ∧ (emb k).val ≤ m + i.val := by
            dsimp [emb]; omega
          have hsub : (⟨m + i.val - (emb k).val, by omega⟩ : Fin (m + 1)) = k := by
            ext; dsimp [emb]; omega
          have hexp : m + n - 1 - (emb k).val = (n - 1 - i.val) + k.val := by dsimp [emb]; omega
          dsimp only [sylvMatrix, v]; split_ifs <;> try (exfalso; omega)
          rw [hsub]
          change f₀ ^ (n - 1 - i.val) * (((a k).map (Int.castRingHom E)).eval d₀ * f₀ ^ k.val) =
            ((a k).map (Int.castRingHom E)).eval d₀ * f₀ ^ (m + n - 1 - (emb k).val)
          rw [hexp, pow_add]
          ring
      rw [hrow, ha, mul_zero]
    · let i' := i.val - n
      have hi'_lt : i' < m := by omega
      have hrow : (∑ j : Fin (m + n), φ (sylvMatrix m n a b i j) * v j) =
          f₀ ^ (m - 1 - i') *
            (∑ k : Fin (n + 1), ((b k).map (Int.castRingHom E)).eval d₀ * f₀ ^ k.val) := by
        rw [Finset.mul_sum]
        let emb : Fin (n + 1) → Fin (m + n) := fun k => ⟨n + i' - k.val, by omega⟩
        have hemb_inj : Function.Injective emb := by
          intro k₁ k₂ heq
          have hval : n + i' - k₁.val = n + i' - k₂.val := congrArg Fin.val heq
          ext; omega
        symm
        refine Finset.sum_of_injOn emb hemb_inj.injOn (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro j _ hnot
          have hbad : ¬ (i' ≤ j.val ∧ j.val ≤ n + i') := by
            intro hgood
            apply hnot
            exact ⟨⟨n + i' - j.val, by omega⟩, Finset.mem_univ _, by ext; dsimp [emb]; omega⟩
          dsimp only [sylvMatrix]; split_ifs <;> first | exfalso; omega | simp
        · intro k _
          have hgood : i' ≤ (emb k).val ∧ (emb k).val ≤ n + i' := by
            dsimp [emb]; omega
          have hsub : (⟨n + i' - (emb k).val, by omega⟩ : Fin (n + 1)) = k := by
            ext; dsimp [emb]; omega
          have hexp : m + n - 1 - (emb k).val = (m - 1 - i') + k.val := by dsimp [emb]; omega
          dsimp only [sylvMatrix, v]; split_ifs <;> try (exfalso; omega)
          rw [hsub]
          change f₀ ^ (m - 1 - i') * (((b k).map (Int.castRingHom E)).eval d₀ * f₀ ^ k.val) =
            ((b k).map (Int.castRingHom E)).eval d₀ * f₀ ^ (m + n - 1 - (emb k).val)
          rw [hexp, pow_add]
          ring
      rw [hrow, hb, mul_zero]
  by_contra hdet_ne
  have hunit : IsUnit M_E :=
    (Matrix.isUnit_iff_isUnit_det M_E).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  have hinj : Function.Injective M_E.mulVec :=
    (Matrix.mulVec_injective_iff_isUnit).mpr hunit
  exact hv_ne (hinj (hmul.trans (Matrix.mulVec_zero M_E).symm))

/-! ### 3. LP Dual Potential Degree Bound on Polynomial Matrix Determinants -/

theorem natDegree_det_le_of_potentials {N D : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin N) (Fin N) R[X]) (u v : Fin N → ℤ)
    (hsum : (∑ i : Fin N, u i) + (∑ j : Fin N, v j) ≤ (D : ℤ))
    (hent : ∀ i j : Fin N, M i j = 0 ∨ ((M i j).natDegree : ℤ) ≤ u i + v j) :
    M.det.natDegree ≤ D := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hsign : (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natDegree ≤
      (∏ i : Fin N, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine hsign.trans ?_
  by_cases hzero : ∃ i : Fin N, M (σ i) i = 0
  · obtain ⟨i, hi0⟩ := hzero
    rw [Finset.prod_eq_zero (f := fun k => M (σ k) k) (Finset.mem_univ i) hi0, Polynomial.natDegree_zero]
    exact Nat.zero_le D
  · push Not at hzero
    have hprod_le : (∏ i : Fin N, M (σ i) i).natDegree ≤
        ∑ i : Fin N, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le Finset.univ (fun i => M (σ i) i)
    refine hprod_le.trans ?_
    have hz : ((∑ i : Fin N, (M (σ i) i).natDegree : ℕ) : ℤ) ≤ (D : ℤ) := by
      push_cast
      calc (∑ i : Fin N, ((M (σ i) i).natDegree : ℤ))
          ≤ ∑ i : Fin N, (u (σ i) + v i) := by
            apply Finset.sum_le_sum
            intro i _
            exact (hent (σ i) i).resolve_left (hzero i)
        _ = (∑ i : Fin N, u (σ i)) + (∑ i : Fin N, v i) := Finset.sum_add_distrib
        _ = (∑ i : Fin N, u i) + (∑ j : Fin N, v j) := by
            rw [Equiv.sum_comp σ u]
        _ ≤ (D : ℤ) := hsum
    exact Int.ofNat_le.mp hz

/-! ### 4. Hermite Last-Column Modular Determinant Certificate -/

theorem hermite_last_col_det_eq_const_mul
    {p N' D : ℕ} [Fact p.Prime]
    (M₀ : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (ZMod p)[X])
    (t : Fin N' → (ZMod p)[X])
    (u : Fin (N' + 1) → (ZMod p)[X])
    (Pbar : (ZMod p)[X])
    (hcol : ∀ i : Fin (N' + 1),
      M₀ i (Fin.last N') = (∑ k : Fin N', M₀ i k.castSucc * t k) + u i * Pbar)
    (dStar : ZMod p)
    (W : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (ZMod p))
    (hW : M₀.map (Polynomial.evalRingHom dStar) * W = 1)
    (hdeg_le : M₀.det.natDegree ≤ D)
    (hPbar_ne : Pbar ≠ 0)
    (hPbar_deg : Pbar.natDegree = D) :
    ∃ c : ZMod p, c ≠ 0 ∧ M₀.det = C c * Pbar ∧ M₀.det.natDegree = D := by
  let Uinv : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (ZMod p)[X] := fun i j =>
    if hj : j.val < N' then M₀ i ⟨j.val, Nat.lt_succ_of_lt hj⟩ else u i
  let T : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (ZMod p)[X] := fun i j =>
    if j.val < N' then
      if i = j then 1 else 0
    else
      if hi : i.val < N' then t ⟨i.val, hi⟩ else Pbar
  have hfac : M₀ = Uinv * T := Matrix.ext fun i j => by
    simp only [Matrix.mul_apply]
    by_cases hj : j.val < N'
    · rw [Finset.sum_eq_single j]
      · simp [Uinv, T, hj]
      · intro k _ hkj
        simp [T, hj, hkj]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
    · have hj_last : j = Fin.last N' := by
        ext; dsimp [Fin.last]; omega
      subst hj_last
      rw [Fin.sum_univ_castSucc, hcol i]
      symm
      refine congrArg₂ ((· + ·) : (ZMod p)[X] → (ZMod p)[X] → (ZMod p)[X]) ?_ ?_
      · apply Finset.sum_congr rfl
        intro k _
        simp [Uinv, T]
      · simp [Uinv, T]
  have hT_tri : T.IsUpperTriangular := by
    intro i j hij
    have hj : j.val < N' := by
      have : j.val < i.val := hij
      omega
    have hne : i ≠ j := ne_of_gt hij
    simp [T, hj, hne]
  have hT_det : T.det = Pbar := by
    rw [Matrix.det_of_isUpperTriangular hT_tri, Fin.prod_univ_castSucc]
    have hprod1 : (∏ k : Fin N', T k.castSucc k.castSucc) = 1 := by
      apply Finset.prod_eq_one
      intro k _
      simp [T]
    have hlast : T (Fin.last N') (Fin.last N') = Pbar := by
      simp [T]
    rw [hprod1, one_mul, hlast]
  have hM_det_fac : M₀.det = Uinv.det * Pbar := by
    rw [hfac, Matrix.det_mul, hT_det]
  -- Prove `M₀.det ≠ 0` by evaluating at `dStar`!
  have hM_det_ne : M₀.det ≠ 0 := by
    intro hz
    have hev := (Polynomial.evalRingHom dStar).map_det M₀
    change (M₀.det).eval dStar = (M₀.map (Polynomial.evalRingHom dStar)).det at hev
    rw [hz, Polynomial.eval_zero] at hev
    have h1 : ((M₀.map (Polynomial.evalRingHom dStar)) * W).det = 1 := by
      rw [hW, Matrix.det_one]
    rw [Matrix.det_mul, ← hev, zero_mul] at h1
    exact zero_ne_one h1
  have hU_det_ne : Uinv.det ≠ 0 := by
    intro hz
    apply hM_det_ne
    rw [hM_det_fac, hz, zero_mul]
  have hdeg_add : M₀.det.natDegree = Uinv.det.natDegree + Pbar.natDegree := by
    rw [hM_det_fac, Polynomial.natDegree_mul hU_det_ne hPbar_ne]
  have hU_deg0 : Uinv.det.natDegree = 0 := by omega
  have hM_degD : M₀.det.natDegree = D := by omega
  have hU_eq_C : Uinv.det = C (Uinv.det.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hU_deg0
  have hc_ne : Uinv.det.coeff 0 ≠ 0 := by
    intro hc0
    apply hU_det_ne
    rw [hU_eq_C, hc0, map_zero]
  exact ⟨Uinv.det.coeff 0, hc_ne, by rw [hM_det_fac, ← hU_eq_C], hM_degD⟩

end MultiplicationBudget.BReflection
