module

public import DropUnion.TaylorDropCerts
public import DropUnion.Prop47SphereProjectorCore

/-! DROP-FLAG §1:
Connecting the dyadic Taylor neighborhood + `7 × 7` low-Taylor certificate around `X³² + X³¹`
(`six_products_taylor_near_X32_add_X31`) to the concrete Grassmannian closures `OmegaA`, `OmegaB`,
`OmegaC`, `OmegaUnion`, degree-drop loci `DropLocus*`, and framed Stiefel bundles `OmegaHat*` via
homogeneous gate-parameter dilation `X ↦ t X` and `taylor_flag_dilation_tendsto`.

Main results:
- `sphereProj_mem_OmegaA`, `sphereProj_mem_OmegaB`, `sphereProj_mem_OmegaC`, `sphereProj_mem_OmegaUnion`
- `sphereProj_mem_DropLocusA`, `sphereProj_mem_DropLocusB`, `sphereProj_mem_DropLocusC`,
  `sphereProj_mem_DropLocusUnion`
- `sphereFrame_mem_OmegaHatA`, `sphereFrame_mem_OmegaHatB`, `sphereFrame_mem_OmegaHatC`,
  `sphereFrame_mem_OmegaHatUnion` -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
noncomputable section

/-! ### Part I: Homogeneous Gate-Parameter Dilation `X ↦ t X` on `wirePolyBasis35` -/

/-- Homogeneous scaling weights `D_factor - d_slot` for gate parameters `0..26` across `Rank32.Shape`. -/
def slotWeight (s : Rank32.Shape) : Fin 35 → ℕ :=
  match s with
  | .square16 =>
    ![1, 1, 3, 2, 3, 2, 3, 2, 7, 6, 4,
      3, 2, 11, 10, 8, 4,
      15, 14, 12, 8, 4, 15, 14, 12, 8, 4,
      0, 0, 0, 0, 0, 0, 0, 0]
  | .product20 =>
    ![1, 1, 3, 2, 3, 2, 3, 2, 7, 6, 4,
      7, 6, 4, 11, 10, 8, 4,
      11, 10, 8, 4, 19, 18, 16, 12, 8,
      0, 0, 0, 0, 0, 0, 0, 0]
  | .product24 =>
    ![1, 1, 3, 2, 3, 2, 3, 2, 7, 6, 4,
      11, 10, 8, 4, 11, 10, 8, 4,
      7, 6, 4, 23, 22, 20, 16, 12,
      0, 0, 0, 0, 0, 0, 0, 0]

/-- Dilated 35-parameter vector `p'_k = p_k * u^{slotWeight s k}` (`u = t⁻¹`). -/
def dilateWireParams (s : Rank32.Shape) (u : ℝ) (p : Fin 35 → ℝ) (k : Fin 35) : ℝ :=
  p k * u ^ slotWeight s k

private lemma dilate_term {t : ℝ} (ht : t ≠ 0) (D d : ℕ) (hd : d ≤ D) (c : ℝ)
    {P Q : ℝ[X]} (hP : P.comp (C t * X) = C (t ^ d) * Q) :
    (C c * P).comp (C t * X) = C (t ^ D) * (C (c * (t⁻¹) ^ (D - d)) * Q) := by
  simp only [mul_comp, C_comp, hP, ← mul_assoc, ← map_mul]
  congr 2
  have hpow : t ^ D = t ^ (D - d) * t ^ d := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hpow]
  have h1 : t ^ (D - d) * (t⁻¹) ^ (D - d) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
  linear_combination -c * t ^ d * h1

private lemma dilate_add (t : ℝ) (D : ℕ) {A A' B B' : ℝ[X]}
    (hA : A.comp (C t * X) = C (t ^ D) * A') (hB : B.comp (C t * X) = C (t ^ D) * B') :
    (A + B).comp (C t * X) = C (t ^ D) * (A' + B') := by
  rw [add_comp, hA, hB, mul_add]

private lemma dilate_mul (t : ℝ) (D1 D2 : ℕ) {A A' B B' : ℝ[X]}
    (hA : A.comp (C t * X) = C (t ^ D1) * A') (hB : B.comp (C t * X) = C (t ^ D2) * B') :
    (A * B).comp (C t * X) = C (t ^ (D1 + D2)) * (A' * B') := by
  rw [mul_comp, hA, hB, pow_add, map_mul]
  ring

/-- Homogeneous dilation identity on all 8 monic basis polynomials of `Rank32.wire`. -/
theorem wirePolyBasis35_comp_C_mul_X (s : Rank32.Shape) {t : ℝ} (ht : t ≠ 0)
    (p : Fin 35 → ℝ) (idx : Fin 8) :
    (wirePolyBasis35 s p idx).comp (C t * X) =
      C (t ^ wirePivotDeg s idx) * wirePolyBasis35 s (dilateWireParams s t⁻¹ p) idx := by
  let p' := dilateWireParams s t⁻¹ p
  have h0 : (1 : ℝ[X]).comp (C t * X) = C (t ^ 0) * (1 : ℝ[X]) := by simp
  have hX : (X : ℝ[X]).comp (C t * X) = C (t ^ 1) * (X : ℝ[X]) := by simp
  have ha : (X * X : ℝ[X]).comp (C t * X) = C (t ^ (1 + 1)) * (X * X : ℝ[X]) :=
    dilate_mul t 1 1 hX hX
  let b := ((X * X) + C (p 0) * X) * ((X * X) + C (p 1) * X)
  let b' := ((X * X) + C (p' 0) * X) * ((X * X) + C (p' 1) * X)
  have hp0 : p' 0 = p 0 * (t⁻¹) ^ (2 - 1) := by cases s <;> rfl
  have hp1 : p' 1 = p 1 * (t⁻¹) ^ (2 - 1) := by cases s <;> rfl
  have hb : b.comp (C t * X) = C (t ^ (2 + 2)) * b' := by
    dsimp only [b, b']
    rw [hp0, hp1]
    exact dilate_mul t 2 2
      (dilate_add t 2 ha (dilate_term ht 2 1 (by decide) (p 0) hX))
      (dilate_add t 2 ha (dilate_term ht 2 1 (by decide) (p 1) hX))
  let c := (b + C (p 2) * X + C (p 3) * (X * X)) * (b + C (p 4) * X + C (p 5) * (X * X))
  let c' := (b' + C (p' 2) * X + C (p' 3) * (X * X)) * (b' + C (p' 4) * X + C (p' 5) * (X * X))
  have hp2 : p' 2 = p 2 * (t⁻¹) ^ (4 - 1) := by cases s <;> rfl
  have hp3 : p' 3 = p 3 * (t⁻¹) ^ (4 - 2) := by cases s <;> rfl
  have hp4 : p' 4 = p 4 * (t⁻¹) ^ (4 - 1) := by cases s <;> rfl
  have hp5 : p' 5 = p 5 * (t⁻¹) ^ (4 - 2) := by cases s <;> rfl
  have hc : c.comp (C t * X) = C (t ^ (4 + 4)) * c' := by
    dsimp only [c, c']
    rw [hp2, hp3, hp4, hp5]
    exact dilate_mul t 4 4
      (dilate_add t 4 (dilate_add t 4 hb (dilate_term ht 4 1 (by decide) (p 2) hX))
        (dilate_term ht 4 2 (by decide) (p 3) ha))
      (dilate_add t 4 (dilate_add t 4 hb (dilate_term ht 4 1 (by decide) (p 4) hX))
        (dilate_term ht 4 2 (by decide) (p 5) ha))
  let d := (b + C (p 6) * X + C (p 7) * (X * X)) * (c + C (p 8) * X + C (p 9) * (X * X) + C (p 10) * b)
  let d' := (b' + C (p' 6) * X + C (p' 7) * (X * X)) * (c' + C (p' 8) * X + C (p' 9) * (X * X) + C (p' 10) * b')
  have hp6 : p' 6 = p 6 * (t⁻¹) ^ (4 - 1) := by cases s <;> rfl
  have hp7 : p' 7 = p 7 * (t⁻¹) ^ (4 - 2) := by cases s <;> rfl
  have hp8 : p' 8 = p 8 * (t⁻¹) ^ (8 - 1) := by cases s <;> rfl
  have hp9 : p' 9 = p 9 * (t⁻¹) ^ (8 - 2) := by cases s <;> rfl
  have hp10 : p' 10 = p 10 * (t⁻¹) ^ (8 - 4) := by cases s <;> rfl
  have hd : d.comp (C t * X) = C (t ^ (4 + 8)) * d' := by
    dsimp only [d, d']
    rw [hp6, hp7, hp8, hp9, hp10]
    exact dilate_mul t 4 8
      (dilate_add t 4 (dilate_add t 4 hb (dilate_term ht 4 1 (by decide) (p 6) hX))
        (dilate_term ht 4 2 (by decide) (p 7) ha))
      (dilate_add t 8 (dilate_add t 8 (dilate_add t 8 hc (dilate_term ht 8 1 (by decide) (p 8) hX))
        (dilate_term ht 8 2 (by decide) (p 9) ha)) (dilate_term ht 8 4 (by decide) (p 10) hb))
  fin_cases idx
  · cases s <;> exact h0
  · cases s <;> exact hX
  · cases s <;> exact ha
  · cases s <;> exact hb
  · cases s <;> exact hc
  · cases s <;> exact hd
  · cases s with
    | square16 =>
      exact dilate_mul t 4 12
        (dilate_add t 4 (dilate_add t 4 hb (dilate_term ht 4 1 (by decide) (p 11) hX))
          (dilate_term ht 4 2 (by decide) (p 12) ha))
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 13) hX))
          (dilate_term ht 12 2 (by decide) (p 14) ha))
          (dilate_term ht 12 4 (by decide) (p 15) hb))
          (dilate_term ht 12 8 (by decide) (p 16) hc))
    | product20 =>
      exact dilate_mul t 8 12
        (dilate_add t 8 (dilate_add t 8 (dilate_add t 8 hc
          (dilate_term ht 8 1 (by decide) (p 11) hX))
          (dilate_term ht 8 2 (by decide) (p 12) ha))
          (dilate_term ht 8 4 (by decide) (p 13) hb))
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 14) hX))
          (dilate_term ht 12 2 (by decide) (p 15) ha))
          (dilate_term ht 12 4 (by decide) (p 16) hb))
          (dilate_term ht 12 8 (by decide) (p 17) hc))
    | product24 =>
      exact dilate_mul t 12 12
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 11) hX))
          (dilate_term ht 12 2 (by decide) (p 12) ha))
          (dilate_term ht 12 4 (by decide) (p 13) hb))
          (dilate_term ht 12 8 (by decide) (p 14) hc))
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 15) hX))
          (dilate_term ht 12 2 (by decide) (p 16) ha))
          (dilate_term ht 12 4 (by decide) (p 17) hb))
          (dilate_term ht 12 8 (by decide) (p 18) hc))
  · cases s with
    | square16 =>
      have he16 := dilate_mul t 4 12
        (dilate_add t 4 (dilate_add t 4 hb (dilate_term ht 4 1 (by decide) (p 11) hX))
          (dilate_term ht 4 2 (by decide) (p 12) ha))
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 13) hX))
          (dilate_term ht 12 2 (by decide) (p 14) ha))
          (dilate_term ht 12 4 (by decide) (p 15) hb))
          (dilate_term ht 12 8 (by decide) (p 16) hc))
      exact dilate_mul t 16 16
        (dilate_add t 16 (dilate_add t 16 (dilate_add t 16 (dilate_add t 16
          (dilate_add t 16 he16 (dilate_term ht 16 1 (by decide) (p 17) hX))
          (dilate_term ht 16 2 (by decide) (p 18) ha))
          (dilate_term ht 16 4 (by decide) (p 19) hb))
          (dilate_term ht 16 8 (by decide) (p 20) hc))
          (dilate_term ht 16 12 (by decide) (p 21) hd))
        (dilate_add t 16 (dilate_add t 16 (dilate_add t 16 (dilate_add t 16
          (dilate_add t 16 he16 (dilate_term ht 16 1 (by decide) (p 22) hX))
          (dilate_term ht 16 2 (by decide) (p 23) ha))
          (dilate_term ht 16 4 (by decide) (p 24) hb))
          (dilate_term ht 16 8 (by decide) (p 25) hc))
          (dilate_term ht 16 12 (by decide) (p 26) hd))
    | product20 =>
      have he20 := dilate_mul t 8 12
        (dilate_add t 8 (dilate_add t 8 (dilate_add t 8 hc
          (dilate_term ht 8 1 (by decide) (p 11) hX))
          (dilate_term ht 8 2 (by decide) (p 12) ha))
          (dilate_term ht 8 4 (by decide) (p 13) hb))
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 14) hX))
          (dilate_term ht 12 2 (by decide) (p 15) ha))
          (dilate_term ht 12 4 (by decide) (p 16) hb))
          (dilate_term ht 12 8 (by decide) (p 17) hc))
      exact dilate_mul t 12 20
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 18) hX))
          (dilate_term ht 12 2 (by decide) (p 19) ha))
          (dilate_term ht 12 4 (by decide) (p 20) hb))
          (dilate_term ht 12 8 (by decide) (p 21) hc))
        (dilate_add t 20 (dilate_add t 20 (dilate_add t 20 (dilate_add t 20
          (dilate_add t 20 he20 (dilate_term ht 20 1 (by decide) (p 22) hX))
          (dilate_term ht 20 2 (by decide) (p 23) ha))
          (dilate_term ht 20 4 (by decide) (p 24) hb))
          (dilate_term ht 20 8 (by decide) (p 25) hc))
          (dilate_term ht 20 12 (by decide) (p 26) hd))
    | product24 =>
      have he24 := dilate_mul t 12 12
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 11) hX))
          (dilate_term ht 12 2 (by decide) (p 12) ha))
          (dilate_term ht 12 4 (by decide) (p 13) hb))
          (dilate_term ht 12 8 (by decide) (p 14) hc))
        (dilate_add t 12 (dilate_add t 12 (dilate_add t 12
          (dilate_add t 12 hd (dilate_term ht 12 1 (by decide) (p 15) hX))
          (dilate_term ht 12 2 (by decide) (p 16) ha))
          (dilate_term ht 12 4 (by decide) (p 17) hb))
          (dilate_term ht 12 8 (by decide) (p 18) hc))
      exact dilate_mul t 8 24
        (dilate_add t 8 (dilate_add t 8 (dilate_add t 8 hc
          (dilate_term ht 8 1 (by decide) (p 19) hX))
          (dilate_term ht 8 2 (by decide) (p 20) ha))
          (dilate_term ht 8 4 (by decide) (p 21) hb))
        (dilate_add t 24 (dilate_add t 24 (dilate_add t 24 (dilate_add t 24
          (dilate_add t 24 he24 (dilate_term ht 24 1 (by decide) (p 22) hX))
          (dilate_term ht 24 2 (by decide) (p 23) ha))
          (dilate_term ht 24 4 (by decide) (p 24) hb))
          (dilate_term ht 24 8 (by decide) (p 25) hc))
          (dilate_term ht 24 12 (by decide) (p 26) hd))

lemma comp_C_mul_X_mem_dilated_span (s : Rank32.Shape) {t : ℝ} (ht : t ≠ 0)
    {p : Fin 35 → ℝ} {W : ℝ[X]}
    (hW : W ∈ Submodule.span ℝ (Set.range (wirePolyBasis35 s p))) :
    W.comp (C t * X) ∈
      Submodule.span ℝ (Set.range (wirePolyBasis35 s (dilateWireParams s t⁻¹ p))) := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨idx, rfl⟩
    rw [wirePolyBasis35_comp_C_mul_X s ht p idx, ← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  | zero =>
    rw [zero_comp]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [add_comp]
    exact Submodule.add_mem _ ihx ihy
  | smul a x _ ih =>
    rw [Polynomial.smul_eq_C_mul, mul_comp, C_comp, ← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ a ih

lemma coeff_comp_C_mul_X (P : ℝ[X]) (t : ℝ) (k : ℕ) :
    (P.comp (C t * X)).coeff k = P.coeff k * t ^ k := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [add_comp, coeff_add, coeff_add, ihP, ihQ, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : k = n
    · subst h; simp
    · simp [h]

/-! ### Part II: Actual-Space Membership & Limit Convergence for `Q_{31} = 1` -/

private lemma nhdsWithin_ne_zero_neBot : (𝓝[≠] (0 : ℝ)).NeBot := by
  rw [Filter.neBot_iff]
  intro hempty
  rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin] at hempty
  obtain ⟨U, hUo, h0U, hUsub⟩ := hempty
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hmem : r / 2 ∈ U ∩ ({0}ᶜ : Set ℝ) := by
    refine ⟨hr_sub ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
      linarith
    · change r / 2 ≠ 0
      linarith
  exact hUsub hmem

private def actualSetOfShape : Rank32.Shape → Set Mat33
  | .square16  => ActualSpacesA
  | .product20 => ActualSpacesB
  | .product24 => ActualSpacesC

def omegaSetOfShape : Rank32.Shape → Set Mat33
  | .square16  => OmegaA
  | .product20 => OmegaB
  | .product24 => OmegaC

private lemma closure_actualSetOfShape (s : Rank32.Shape) :
    closure (actualSetOfShape s) = omegaSetOfShape s := by
  cases s <;> rfl

private lemma isClosed_omegaSetOfShape (s : Rank32.Shape) :
    IsClosed (omegaSetOfShape s) := by
  rw [← closure_actualSetOfShape]
  exact isClosed_closure

private lemma projOfSubspace8_dilated_mem_actual (s : Rank32.Shape) (p' : Fin 35 → ℝ) :
    projOfSubspace8 (Submodule.map polyToE32
      (Submodule.span ℝ (Set.range (wirePolyBasis35 s p')))) ∈ actualSetOfShape s := by
  cases s with
  | square16 =>
    rw [wirePolyBasis35_span_A p']
    exact projOfPolySpace_wiring_mem_ActualSpacesA (AScalar.parse p')
  | product20 =>
    rw [wirePolyBasis35_span_B p']
    exact projOfPolySpace_bwire_mem_ActualSpacesB (BCWire.B.parse p')
  | product24 =>
    rw [wirePolyBasis35_span_C p']
    exact projOfPolySpace_cwire_mem_ActualSpacesC (BCWire.C.parse p')

/-- Linear independence of any 8-tuple `G : Fin 8 → E32` that has the `7 × 7` identity block on
rows `0..6` for `i < 7`, `0` on rows `0..6` for `i = 7`, and `1` at row `31` for `i = 7`. -/
private lemma li_of_triangular_flag_31 {G : Fin 8 → E32}
    (hlow : ∀ (m : Fin 7) (j : Fin 7),
      G ⟨m.val, by omega⟩ ⟨j.val, by omega⟩ = if j = m then 1 else 0)
    (h7_low : ∀ j : Fin 7, G 7 ⟨j.val, by omega⟩ = 0)
    (h7_31 : G 7 ⟨31, by decide⟩ = 1) :
    LinearIndependent ℝ G := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcj0 : ∀ j : Fin 7, c ⟨j.val, by omega⟩ = 0 := by
    intro j
    have hj := congrFun hc ⟨j.val, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_eight] at hj
    have h7z : c 7 * G 7 ⟨j.val, by omega⟩ = 0 := by rw [h7_low j, mul_zero]
    rw [h7z, add_zero] at hj
    have h0 : G 0 ⟨j.val, by omega⟩ = if j = 0 then 1 else 0 := hlow 0 j
    have h1 : G 1 ⟨j.val, by omega⟩ = if j = 1 then 1 else 0 := hlow 1 j
    have h2 : G 2 ⟨j.val, by omega⟩ = if j = 2 then 1 else 0 := hlow 2 j
    have h3 : G 3 ⟨j.val, by omega⟩ = if j = 3 then 1 else 0 := hlow 3 j
    have h4 : G 4 ⟨j.val, by omega⟩ = if j = 4 then 1 else 0 := hlow 4 j
    have h5 : G 5 ⟨j.val, by omega⟩ = if j = 5 then 1 else 0 := hlow 5 j
    have h6 : G 6 ⟨j.val, by omega⟩ = if j = 6 then 1 else 0 := hlow 6 j
    rw [h0, h1, h2, h3, h4, h5, h6] at hj
    fin_cases j <;> simpa using hj
  have hc7 : c 7 = 0 := by
    have h31 := congrFun hc ⟨31, by decide⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_eight] at h31
    have hc0 : c 0 = 0 := hcj0 0
    have hc1 : c 1 = 0 := hcj0 1
    have hc2 : c 2 = 0 := hcj0 2
    have hc3 : c 3 = 0 := hcj0 3
    have hc4 : c 4 = 0 := hcj0 4
    have hc5 : c 5 = 0 := hcj0 5
    have hc6 : c 6 = 0 := hcj0 6
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, h7_31] at h31
    linarith only [h31]
  intro i
  fin_cases i
  · exact hcj0 0
  · exact hcj0 1
  · exact hcj0 2
  · exact hcj0 3
  · exact hcj0 4
  · exact hcj0 5
  · exact hcj0 6
  · exact hc7

/-- Core Taylor dilation limit for normalized targets `Q : E32` with `Q 0..6 = 0`, `Q 31 = 1`,
`Q 32 = 0`: `projOfFrame (gramSchmidt8 (sphereFrame Q)) ∈ omegaSetOfShape s`. -/
private theorem sphereFrame_Q31_one_mem_omega (s : Rank32.Shape) {Q : E32}
    (hQ_low : ∀ k : Fin 33, k.val ≤ 6 → Q k = 0)
    (hQ_31 : Q ⟨31, by decide⟩ = 1)
    (hQ_32 : inPi31 Q) :
    projOfFrame (gramSchmidt8 (sphereFrame Q)) ∈ omegaSetOfShape s := by
  obtain ⟨δ, M, hδ, hM0, hcert⟩ := six_products_taylor_near_X32_add_X31 s
  let B_Q : ℝ := ∑ k : Fin 33, |Q k|
  have hBQ_nn : 0 ≤ B_Q := Finset.sum_nonneg fun k _ => abs_nonneg (Q k)
  let t0 : ℝ := min 1 (δ / (B_Q + 1))
  have ht0_pos : 0 < t0 := lt_min zero_lt_one (div_pos hδ (by linarith only [hBQ_nn]))
  -- Define `q_t(X) = X^32 + X^31 + ∑_{k ∈ 7..30} Q_k t^{31 - k} X^k`
  let qPoly : ℝ → ℝ[X] := fun t =>
    X ^ 32 + X ^ 31 +
      ∑ k ∈ (Finset.univ : Finset (Fin 33)).filter (fun k => 7 ≤ k.val ∧ k.val ≤ 30),
        C (Q k * t ^ (31 - k.val)) * X ^ k.val
  have hq_deg : ∀ t : ℝ, (qPoly t).natDegree ≤ 32 := by
    intro t
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    dsimp only [qPoly]
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_sum_finset]
    have h32 : N ≠ 32 := by omega
    have h31 : N ≠ 31 := by omega
    simp only [h32, h31, ↓reduceIte, add_zero, zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [coeff_C_mul, coeff_X_pow]
    have hNk : N ≠ k.val := by omega
    simp [hNk]
  have hq_coeff : ∀ (t : ℝ) (i : Fin 33),
      (qPoly t).coeff i.val =
        if i.val = 32 then 1
        else if i.val = 31 then 1
        else if 7 ≤ i.val ∧ i.val ≤ 30 then Q i * t ^ (31 - i.val)
        else 0 := by
    intro t i
    dsimp only [qPoly]
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_sum_finset]
    by_cases h32 : i.val = 32
    · have hnot : ¬ (7 ≤ i.val ∧ i.val ≤ 30) := by omega
      have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 33 => 7 ≤ k.val ∧ k.val ≤ 30),
          (C (Q k * t ^ (31 - k.val)) * X ^ k.val).coeff i.val = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_filter] at hk
        rw [coeff_C_mul, coeff_X_pow]
        have hne : i.val ≠ k.val := by omega
        simp [hne]
      rw [hsum0]; simp [h32]
    · by_cases h31 : i.val = 31
      · have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 33 => 7 ≤ k.val ∧ k.val ≤ 30),
            (C (Q k * t ^ (31 - k.val)) * X ^ k.val).coeff i.val = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_filter] at hk
          rw [coeff_C_mul, coeff_X_pow]
          have hne : i.val ≠ k.val := by omega
          simp [hne]
        rw [hsum0]; simp [h31]
      · by_cases hmid : 7 ≤ i.val ∧ i.val ≤ 30
        · simp only [h32, h31, hmid, ↓reduceIte, add_zero, zero_add]
          rw [Finset.sum_eq_single i]
          · rw [coeff_C_mul, coeff_X_pow]; simp
          · intro k _ hki
            rw [coeff_C_mul, coeff_X_pow]
            have hne : i.val ≠ k.val := fun e => hki (Fin.ext e).symm
            simp [hne]
          · intro hnot
            exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmid⟩)).elim
        · simp only [h32, h31, hmid, ↓reduceIte, add_zero, zero_add]
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_filter] at hk
          rw [coeff_C_mul, coeff_X_pow]
          have hne : i.val ≠ k.val := by omega
          simp [hne]
  have hq_near : ∀ {t : ℝ}, |t| ≤ t0 → ∀ i : Fin 33,
      |(X ^ 32 + X ^ 31 : ℝ[X]).coeff i.val - (qPoly t).coeff i.val| ≤ δ := by
    intro t ht i
    have ht1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
    have htd : |t| ≤ δ / (B_Q + 1) := ht.trans (min_le_right _ _)
    rw [hq_coeff t i, coeff_add, coeff_X_pow, coeff_X_pow]
    by_cases h32 : i.val = 32
    · simp [h32, hδ.le]
    · by_cases h31 : i.val = 31
      · simp [h31, hδ.le]
      · by_cases hmid : 7 ≤ i.val ∧ i.val ≤ 30
        · simp only [h32, h31, hmid.1, hmid.2, and_self, ↓reduceIte, add_zero, zero_sub, abs_neg, abs_mul, abs_pow]
          have hexp : 1 ≤ 31 - i.val := by omega
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hexp
          have hpow_le : |t| ^ (31 - i.val) ≤ |t| := by
            rw [hr, pow_add, pow_one]
            calc |t| * |t| ^ r ≤ |t| * 1 ^ r :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht1 r) (abs_nonneg t)
              _ = |t| := by simp
          have hQi_le : |Q i| ≤ B_Q :=
            Finset.single_le_sum (fun k _ => abs_nonneg (Q k)) (Finset.mem_univ i)
          calc |Q i| * |t| ^ (31 - i.val)
              ≤ B_Q * |t| := mul_le_mul hQi_le hpow_le (pow_nonneg (abs_nonneg t) _) hBQ_nn
            _ ≤ (B_Q + 1) * (δ / (B_Q + 1)) :=
                mul_le_mul (by linarith only []) htd (abs_nonneg t) (by linarith only [hBQ_nn])
            _ = δ := mul_div_cancel₀ δ (by linarith only [hBQ_nn])
        · simp [h32, h31, hmid, hδ.le]
  -- Choose witness `(p_t, U_t)` for `|t| ≤ t0`, else dummy `0`
  let hex_all : ∀ t : ℝ, ∃ (p : Fin 35 → ℝ) (U : Fin 7 → ℝ[X]),
      (|t| ≤ t0 →
        Rank32.wire s (fun j => C (p j)) X = qPoly t ∧
        (∀ m : Fin 7, U m ∈ Submodule.span ℝ (Set.range (wirePolyBasis35 s p))) ∧
        (∀ m : Fin 7, HasCap 32 (U m)) ∧
        (∀ m i : Fin 7, (U m).coeff i.val = if i = m then 1 else 0) ∧
        (∀ m : Fin 7, ∀ k : Fin 33, |(U m).coeff k.val| ≤ M)) := by
    intro t
    by_cases ht : |t| ≤ t0
    · obtain ⟨p, hp, U, hU1, hU2, hU3, hU4⟩ := hcert (qPoly t) (hq_deg t) (hq_near ht)
      exact ⟨p, U, fun _ => ⟨hp, hU1, hU2, hU3, hU4⟩⟩
    · exact ⟨0, 0, fun h => (ht h).elim⟩
  choose pWit UWit hWit using hex_all
  -- Define bounded remainder `R : Fin 8 → ℝ → E32` matching `taylor_flag_dilation_tendsto`
  let R : Fin 8 → ℝ → E32 := fun i t k =>
    if hi : i.val < 7 then
      if ht : |t| ≤ t0 ∧ 7 ≤ k.val then
        (UWit t ⟨i.val, hi⟩).coeff k.val * t ^ (k.val - (i.val + 1))
      else 0
    else 0
  have hR_bound : ∀ (i : Fin 8) (t : ℝ) (k : Fin 33), |R i t k| ≤ M := by
    intro i t k
    dsimp only [R]
    by_cases hi : i.val < 7
    · simp only [hi, ↓reduceDIte]
      by_cases htk : |t| ≤ t0 ∧ 7 ≤ k.val
      · simp only [htk.1, htk.2, and_self, ↓reduceDIte, abs_mul, abs_pow]
        have ht1 : |t| ≤ 1 := htk.1.trans (min_le_left _ _)
        have hpow1 : |t| ^ (k.val - (i.val + 1)) ≤ 1 := by
          calc |t| ^ (k.val - (i.val + 1))
              ≤ 1 ^ (k.val - (i.val + 1)) := pow_le_pow_left₀ (abs_nonneg t) ht1 _
            _ = 1 := one_pow _
        calc |(UWit t ⟨i.val, hi⟩).coeff k.val| * |t| ^ (k.val - (i.val + 1))
            ≤ M * 1 := mul_le_mul ((hWit t htk.1).2.2.2.2 ⟨i.val, hi⟩ k) hpow1
                (pow_nonneg (abs_nonneg t) _) hM0
          _ = M := mul_one M
      · simp only [htk, ↓reduceDIte, abs_zero]; exact hM0
    · simp only [hi, ↓reduceDIte, abs_zero]; exact hM0
  let vFlag : ℝ → Fin 8 → E32 := fun t i =>
    if h : i.val < 7 then
      (t ^ i.val) • ebasis ⟨i.val, by omega⟩ + (t ^ (i.val + 1)) • R i t
    else
      (t ^ 7) • (Q + t • e32 + t • R i t)
  let GFlag : ℝ → Fin 8 → E32 := fun t i => (t ^ i.val)⁻¹ • vFlag t i
  have htend_G : Tendsto GFlag (𝓝[≠] (0 : ℝ)) (𝓝 (sphereFrame Q)) :=
    taylor_flag_dilation_tendsto Q R M hR_bound
  -- Key algebraic identity for `0 < |t| ≤ t0`: `vFlag t i` is in the dilated 8-space, and `GFlag t` is LI!
  have hG_li : ∀ {t : ℝ}, t ≠ 0 → LinearIndependent ℝ (GFlag t) := by
    intro t ht
    refine li_of_triangular_flag_31 (fun m j => ?_) (fun j => ?_) ?_
    · have hm7 : (⟨m.val, by omega⟩ : Fin 8).val < 7 := m.isLt
      have hj_not7 : ¬ (|t| ≤ t0 ∧ 7 ≤ (⟨j.val, by omega⟩ : Fin 33).val) := by
        rintro ⟨_, h7⟩; dsimp at h7; omega
      dsimp only [GFlag, vFlag, R]
      simp only [hm7, ↓reduceDIte, hj_not7, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero,
        add_zero, ebasis]
      rw [inv_mul_cancel_left₀ (pow_ne_zero m.val ht)]
      exact if_congr ⟨fun h => Fin.ext (congrArg (Fin.val : Fin 33 → ℕ) h),
        fun h => by subst h; rfl⟩ rfl rfl
    · have hnot7 : ¬ ((7 : Fin 8).val < 7) := by decide
      dsimp only [GFlag, vFlag, R]
      simp only [hnot7, ↓reduceDIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, add_zero]
      have hQj : Q ⟨j.val, by omega⟩ = 0 := hQ_low ⟨j.val, by omega⟩ (by dsimp; omega)
      have he32j : e32 ⟨j.val, by omega⟩ = 0 := by
        unfold e32 ebasis
        have hne : (⟨j.val, by omega⟩ : Fin 33) ≠ Fin.last 32 := by
          intro h; have := congrArg (Fin.val : Fin 33 → ℕ) h; change j.val = 32 at this; omega
        simp only [hne, ↓reduceIte]
      rw [hQj, he32j, mul_zero, add_zero, mul_zero, mul_zero]
    · have hnot7 : ¬ ((7 : Fin 8).val < 7) := by decide
      dsimp only [GFlag, vFlag, R]
      simp only [hnot7, ↓reduceDIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, add_zero]
      have he32_31 : e32 ⟨31, by decide⟩ = 0 := by
        unfold e32 ebasis
        have hne : (⟨31, by decide⟩ : Fin 33) ≠ Fin.last 32 := by decide
        simp only [hne, ↓reduceIte]
      rw [hQ_31, he32_31, mul_zero, add_zero]
      change (t ^ 7)⁻¹ * (t ^ 7 * 1) = 1
      rw [mul_one, inv_mul_cancel₀ (pow_ne_zero 7 ht)]
  have hQ_li : LinearIndependent ℝ (sphereFrame Q) := by
    refine li_of_triangular_flag_31 (fun m j => ?_) (fun j => ?_) ?_
    · unfold sphereFrame
      have hm7 : (⟨m.val, by omega⟩ : Fin 8).val < 7 := m.isLt
      simp only [hm7, ↓reduceDIte, ebasis]
      exact if_congr ⟨fun h => Fin.ext (congrArg (Fin.val : Fin 33 → ℕ) h),
        fun h => by subst h; rfl⟩ rfl rfl
    · unfold sphereFrame
      have hnot7 : ¬ ((7 : Fin 8).val < 7) := by decide
      simp only [hnot7, ↓reduceDIte]
      exact hQ_low ⟨j.val, by omega⟩ (by dsimp; omega)
    · unfold sphereFrame
      have hnot7 : ¬ ((7 : Fin 8).val < 7) := by decide
      simp only [hnot7, ↓reduceDIte]
      exact hQ_31
  -- Show `projOfFrame (gramSchmidt8 (GFlag t)) ∈ actualSetOfShape s` for `0 < |t| ≤ t0`!
  have hG_actual : ∀ {t : ℝ}, t ≠ 0 → |t| ≤ t0 →
      projOfFrame (gramSchmidt8 (GFlag t)) ∈ actualSetOfShape s := by
    intro t ht0 ht_le
    obtain ⟨hwire, hU_mem, _, hU_id, _⟩ := hWit t ht_le
    let p' := dilateWireParams s t⁻¹ (pWit t)
    let W_poly := Submodule.span ℝ (Set.range (wirePolyBasis35 s p'))
    let U_E32 := Submodule.map polyToE32 W_poly
    have hv_mem : ∀ i : Fin 8, GFlag t i ∈ U_E32 := by
      intro i
      dsimp only [GFlag]
      refine Submodule.smul_mem _ _ ?_
      by_cases hi : i.val < 7
      · have hveq : vFlag t i = polyToE32 ((UWit t ⟨i.val, hi⟩).comp (C t * X)) := by
          ext k
          dsimp only [vFlag, R, polyToE32, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [hi, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [coeff_comp_C_mul_X]
          by_cases hk7 : 7 ≤ k.val
          · have htk : |t| ≤ t0 ∧ 7 ≤ k.val := ⟨ht_le, hk7⟩
            have hne_eb : ebasis ⟨i.val, by omega⟩ k = 0 := by
              unfold ebasis
              have hne : k ≠ ⟨i.val, by omega⟩ := by
                intro h; have := congrArg (Fin.val : Fin 33 → ℕ) h; dsimp at this; omega
              simp only [hne, ↓reduceIte]
            simp only [htk, hne_eb, mul_zero, zero_add]
            have hexp : i.val + 1 + (k.val - (i.val + 1)) = k.val := by omega
            calc t ^ (i.val + 1) * ((UWit t ⟨i.val, hi⟩).coeff k.val * t ^ (k.val - (i.val + 1)))
                = (UWit t ⟨i.val, hi⟩).coeff k.val * (t ^ (i.val + 1) * t ^ (k.val - (i.val + 1))) := by ring
              _ = (UWit t ⟨i.val, hi⟩).coeff k.val * t ^ k.val := by rw [← pow_add, hexp]
          · have hnot_tk : ¬ (|t| ≤ t0 ∧ 7 ≤ k.val) := fun h => hk7 h.2
            simp only [hnot_tk, ↓reduceDIte, mul_zero, add_zero]
            have hk_lt : k.val < 7 := by omega
            have hid := hU_id ⟨i.val, hi⟩ ⟨k.val, hk_lt⟩
            dsimp at hid
            rw [hid]
            unfold ebasis
            by_cases hki : k.val = i.val
            · have h1 : (⟨k.val, hk_lt⟩ : Fin 7) = ⟨i.val, hi⟩ := Fin.ext hki
              have h2 : k = (⟨i.val, by omega⟩ : Fin 33) := Fin.ext hki
              simp only [h2, ↓reduceIte, mul_one, one_mul]
            · have h1 : (⟨k.val, hk_lt⟩ : Fin 7) ≠ ⟨i.val, hi⟩ := fun e => hki (congrArg (Fin.val : Fin 7 → ℕ) e)
              have h2 : k ≠ (⟨i.val, by omega⟩ : Fin 33) := fun e => hki (congrArg (Fin.val : Fin 33 → ℕ) e)
              simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
        rw [hveq]
        exact ⟨(UWit t ⟨i.val, hi⟩).comp (C t * X),
          comp_C_mul_X_mem_dilated_span s ht0 (hU_mem ⟨i.val, hi⟩), rfl⟩
      · have hveq : vFlag t i = (t ^ 24)⁻¹ • polyToE32 ((qPoly t).comp (C t * X)) := by
          ext k
          dsimp only [vFlag, R, polyToE32, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [hi, ↓reduceDIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, add_zero]
          rw [coeff_comp_C_mul_X, hq_coeff t k]
          have ht24 : t ^ 24 ≠ 0 := pow_ne_zero 24 ht0
          by_cases hk32 : k.val = 32
          · have hk_last : k = Fin.last 32 := Fin.ext hk32
            subst hk_last
            have hQ0 : Q (Fin.last 32) = 0 := hQ_32
            have he1 : e32 (Fin.last 32) = 1 := by simp [e32, ebasis]
            simp only [Fin.val_last, ↓reduceIte, hQ0, he1, zero_add, mul_one, one_mul]
            have h32 : t ^ 32 = t ^ 24 * (t ^ 7 * t) := by ring
            rw [h32, inv_mul_cancel_left₀ ht24]
          · by_cases hk31 : k.val = 31
            · have hk_31 : k = ⟨31, by decide⟩ := Fin.ext hk31
              subst hk_31
              have he0 : e32 ⟨31, by decide⟩ = 0 := by
                unfold e32 ebasis
                have hne : (⟨31, by decide⟩ : Fin 33) ≠ Fin.last 32 := by decide
                simp only [hne, ↓reduceIte]
              simp only [show ¬ ((31 : ℕ) = 32) by decide, ↓reduceIte, hQ_31, he0, mul_zero,
                add_zero, mul_one, one_mul]
              have h31 : t ^ 31 = t ^ 24 * t ^ 7 := by ring
              rw [h31, inv_mul_cancel_left₀ ht24]
            · have he0 : e32 k = 0 := by
                unfold e32 ebasis
                have hne : k ≠ Fin.last 32 := fun e => hk32 (congrArg (Fin.val : Fin 33 → ℕ) e)
                simp only [hne, ↓reduceIte]
              by_cases hmid : 7 ≤ k.val ∧ k.val ≤ 30
              · simp only [hk32, hk31, hmid.1, hmid.2, and_self, ↓reduceIte, he0, mul_zero, add_zero]
                have hexp : 31 - k.val + k.val = 31 := by omega
                have h31 : Q k * t ^ (31 - k.val) * t ^ k.val = t ^ 24 * (t ^ 7 * Q k) := by
                  calc Q k * t ^ (31 - k.val) * t ^ k.val
                      = Q k * (t ^ (31 - k.val) * t ^ k.val) := by ring
                    _ = Q k * t ^ 31 := by rw [← pow_add, hexp]
                    _ = t ^ 24 * (t ^ 7 * Q k) := by ring
                rw [h31, inv_mul_cancel_left₀ ht24]
              · have hlow6 : k.val ≤ 6 := by have := k.isLt; omega
                simp only [hk32, hk31, hmid, ↓reduceIte, hQ_low k hlow6, he0, mul_zero,
                  add_zero, zero_mul]
        rw [hveq]
        refine Submodule.smul_mem _ _ ⟨(qPoly t).comp (C t * X), ?_, rfl⟩
        rw [← hwire]
        exact comp_C_mul_X_mem_dilated_span s ht0
          (wire_mem_span_wirePolyBasis35 s (pWit t))
    have hsub_le : Submodule.span ℝ (Set.range (GFlag t)) ≤ U_E32 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hv_mem i
    have hr1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (GFlag t))) = 8 := by
      rw [finrank_span_eq_card (hG_li ht0), Fintype.card_fin]
    have hr2 : Module.finrank ℝ U_E32 = 8 := by
      have hmap_eq : U_E32 = Submodule.span ℝ (Set.range (wireBasis35 s p')) := by
        dsimp only [U_E32, W_poly]
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [hmap_eq, finrank_span_eq_card (linearIndependent_wireBasis35 s p'), Fintype.card_fin]
    have hspan_eq : Submodule.span ℝ (Set.range (GFlag t)) = U_E32 :=
      Submodule.eq_of_le_of_finrank_eq hsub_le (hr1.trans hr2.symm)
    rw [← projOfSubspace8_eq_of_basis (hG_li ht0) hspan_eq]
    exact projOfSubspace8_dilated_mem_actual s p'
  -- Pass to the limit `t → 0` (`t ≠ 0`) through `S_li = {sphereFrame Q} ∪ {GFlag t | t ≠ 0}`!
  let S_li : Set (Fin 8 → E32) := insert (sphereFrame Q) (GFlag '' {t : ℝ | t ≠ 0})
  have hS_li : ∀ H ∈ S_li, LinearIndependent ℝ H := by
    intro H hH
    rcases hH with rfl | ⟨t, ht, rfl⟩
    · exact hQ_li
    · exact hG_li ht
  have hcont_at : ContinuousWithinAt (fun H => projOfFrame (gramSchmidt8 H)) S_li (sphereFrame Q) :=
    cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hS_li) (mapsTo_univ _ _)
      (sphereFrame Q) (Set.mem_insert _ _)
  have htend_within : Tendsto GFlag (𝓝[≠] (0 : ℝ)) (𝓝[S_li] (sphereFrame Q)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within GFlag htend_G
      (eventually_nhdsWithin_of_forall fun t ht => Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)
  have htend_proj : Tendsto (fun t : ℝ => projOfFrame (gramSchmidt8 (GFlag t)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (projOfFrame (gramSchmidt8 (sphereFrame Q)))) :=
    hcont_at.tendsto.comp htend_within
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      projOfFrame (gramSchmidt8 (GFlag t)) ∈ omegaSetOfShape s := by
    have hball : Metric.ball (0 : ℝ) t0 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 ht0_pos
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht_ball ht_ne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
    rw [← closure_actualSetOfShape]
    exact subset_closure (hG_actual ht_ne ht_ball.le)
  have _ : (𝓝[≠] (0 : ℝ)).NeBot := nhdsWithin_ne_zero_neBot
  exact (isClosed_omegaSetOfShape s).mem_of_tendsto htend_proj hev_mem

/-! ### Part III: Full `DropSphere24` Inclusion in `Omega*`, `DropLocus*`, and `OmegaHat*` -/

private theorem sphereProj_mem_omega_of_ne_zero (s : Rank32.Shape) {P : E32}
    (hP : P ∈ DropSphere24) (hc : P ⟨31, by decide⟩ ≠ 0) :
    sphereProj P ∈ omegaSetOfShape s := by
  let c := P ⟨31, by decide⟩
  let Q : E32 := c⁻¹ • P
  have hQ_low : ∀ k : Fin 33, k.val ≤ 6 → Q k = 0 := by
    intro k hk; simp [Q, hP.1 k hk]
  have hQ_31 : Q ⟨31, by decide⟩ = 1 := by
    dsimp only [Q, c, Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hc
  have hQ_32 : inPi31 Q := by
    unfold inPi31; dsimp only [Q, Pi.smul_apply, smul_eq_mul]; rw [hP.2.1, mul_zero]
  have hQ_mem := sphereFrame_Q31_one_mem_omega s hQ_low hQ_31 hQ_32
  -- Show `projOfFrame (gramSchmidt8 (sphereFrame Q)) = sphereProj P`!
  have hP_fr : IsFrame8 (sphereFrame P) := (sphereFrame_isFrame8Pi31 hP).1
  have hP_proj : sphereProj P ∈ Gr8 := ⟨sphereFrame P, hP_fr, rfl⟩
  have hQ_li : LinearIndependent ℝ (sphereFrame Q) := by
    refine li_of_triangular_flag_31 (fun m j => ?_) (fun j => ?_) ?_
    · unfold sphereFrame
      have hm7 : (⟨m.val, by omega⟩ : Fin 8).val < 7 := m.isLt
      simp only [hm7, ↓reduceDIte, ebasis]
      exact if_congr ⟨fun h => Fin.ext (congrArg (Fin.val : Fin 33 → ℕ) h),
        fun h => by subst h; rfl⟩ rfl rfl
    · unfold sphereFrame
      have hnot7 : ¬ ((7 : Fin 8).val < 7) := by decide
      simp only [hnot7, ↓reduceDIte]
      exact hQ_low ⟨j.val, by omega⟩ (by dsimp; omega)
    · unfold sphereFrame
      have hnot7 : ¬ ((7 : Fin 8).val < 7) := by decide
      simp only [hnot7, ↓reduceDIte]
      exact hQ_31
  have hfix : ∀ i : Fin 8, matVec33 (sphereProj P) (sphereFrame Q i) = sphereFrame Q i := by
    intro i
    rw [← mem_subspaceOfProj_iff]
    unfold sphereProj
    rw [subspaceOfProj_projOfFrame hP_fr]
    unfold sphereFrame
    by_cases hi : i.val < 7
    · simp only [hi, ↓reduceDIte]
      have hmem : sphereFrame P i ∈ Submodule.span ℝ (Set.range (sphereFrame P)) :=
        Submodule.subset_span ⟨i, rfl⟩
      unfold sphereFrame at hmem
      simpa only [hi, ↓reduceDIte] using hmem
    · simp only [hi, ↓reduceDIte]
      have hmem : sphereFrame P 7 ∈ Submodule.span ℝ (Set.range (sphereFrame P)) :=
        Submodule.subset_span ⟨7, rfl⟩
      have hnot7 : ¬ ((7 : Fin 8).val < 7) := by decide
      unfold sphereFrame at hmem
      simp only [hnot7, ↓reduceDIte] at hmem
      exact Submodule.smul_mem _ c⁻¹ hmem
  have heq := (eq_projOfFrame_gramSchmidt8_of_fixes hP_proj hQ_li hfix).2
  rwa [heq]

theorem sphereProj_mem_omegaSetOfShape (s : Rank32.Shape) {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ omegaSetOfShape s := by
  by_cases hc : P ⟨31, by decide⟩ ≠ 0
  · exact sphereProj_mem_omega_of_ne_zero s hP hc
  · push Not at hc
    -- Approximate `P` on `DropSphere24` by `P_u = (√(1 + u²))⁻¹ • (P + u • e_{31})` as `u → 0` (`u ≠ 0`)!
    let e31 : E32 := ebasis ⟨31, by decide⟩
    let P_approx : ℝ → E32 := fun u => (Real.sqrt (1 + u ^ 2))⁻¹ • (P + u • e31)
    have hmem_S24 : ∀ {u : ℝ}, P_approx u ∈ DropSphere24 := by
      intro u
      have hpos : 0 < 1 + u ^ 2 := by positivity
      have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hpos
      refine ⟨fun k hk => ?_, ?_, ?_⟩
      · dsimp only [P_approx, e31, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        have he0 : ebasis ⟨31, by decide⟩ k = 0 := by
          unfold ebasis
          have hne : k ≠ ⟨31, by decide⟩ := by
            intro h; have := congrArg (Fin.val : Fin 33 → ℕ) h; change k.val = 31 at this; omega
          simp only [hne, ↓reduceIte]
        rw [hP.1 k hk, he0, mul_zero, add_zero, mul_zero]
      · unfold inPi31; dsimp only [P_approx, e31, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        have he0 : ebasis ⟨31, by decide⟩ (Fin.last 32) = 0 := by
          unfold ebasis
          have hne : Fin.last 32 ≠ (⟨31, by decide⟩ : Fin 33) := by decide
          simp only [hne, ↓reduceIte]
        rw [hP.2.1, he0, mul_zero, add_zero, mul_zero]
      · dsimp [P_approx]
        unfold normSq33
        rw [dot33_smul_left, dot33_smul_right, dot33_add_left, dot33_add_right, dot33_add_right,
          dot33_smul_left, dot33_smul_right, dot33_smul_left, dot33_smul_right]
        have hPe31 : dot33 P e31 = 0 := by rw [dot33_ebasis_right]; exact hc
        have he31P : dot33 e31 P = 0 := by rw [dot33_ebasis_left]; exact hc
        have he31_sq : dot33 e31 e31 = 1 := normSq33_ebasis ⟨31, by decide⟩
        have hP_sq : dot33 P P = 1 := hP.2.2
        rw [hP_sq, hPe31, he31P, he31_sq]
        have hsqrt_sq : Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) = 1 + u ^ 2 :=
          Real.mul_self_sqrt hpos.le
        field_simp [hsq_pos.ne']
        nlinarith [hsqrt_sq]
    have h31_ne : ∀ {u : ℝ}, u ≠ 0 → P_approx u ⟨31, by decide⟩ ≠ 0 := by
      intro u hu
      have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [P_approx, e31, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have he1 : ebasis ⟨31, by decide⟩ ⟨31, by decide⟩ = 1 := by simp [ebasis]
      rw [hc, he1, mul_one, zero_add]
      exact mul_ne_zero (inv_ne_zero hsq_pos.ne') hu
    have hcont_P : Continuous P_approx := by
      have hc1 : Continuous (fun u : ℝ => (Real.sqrt (1 + u ^ 2))⁻¹) := by
        refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))) ?_
        intro u
        exact (Real.sqrt_pos.mpr (by positivity)).ne'
      have hc2 : Continuous (fun u : ℝ => P + u • e31) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact hc1.smul hc2
    have hP0 : P_approx 0 = P := by
      dsimp [P_approx]
      simp
    have htend : Tendsto (fun u : ℝ => sphereProj (P_approx u)) (𝓝[≠] (0 : ℝ)) (𝓝 (sphereProj P)) := by
      rw [← hP0]
      exact ((continuous_sphereProj.comp hcont_P).tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ u : ℝ in 𝓝[≠] (0 : ℝ), sphereProj (P_approx u) ∈ omegaSetOfShape s := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact sphereProj_mem_omega_of_ne_zero s hmem_S24 (h31_ne hu)
    have _ : (𝓝[≠] (0 : ℝ)).NeBot := nhdsWithin_ne_zero_neBot
    exact (isClosed_omegaSetOfShape s).mem_of_tendsto htend hev

theorem sphereProj_mem_OmegaA {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ OmegaA :=
  sphereProj_mem_omegaSetOfShape .square16 hP

theorem sphereProj_mem_OmegaB {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ OmegaB :=
  sphereProj_mem_omegaSetOfShape .product20 hP

theorem sphereProj_mem_OmegaC {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ OmegaC :=
  sphereProj_mem_omegaSetOfShape .product24 hP

theorem sphereProj_mem_OmegaUnion {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ OmegaUnion :=
  Or.inl (Or.inl (sphereProj_mem_OmegaA hP))

theorem sphereProj_mem_DropLocusA {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ DropLocusA :=
  ⟨sphereProj_mem_OmegaA hP, sphereProj_mem_Gr8Pi31 hP⟩

theorem sphereProj_mem_DropLocusB {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ DropLocusB :=
  ⟨sphereProj_mem_OmegaB hP, sphereProj_mem_Gr8Pi31 hP⟩

theorem sphereProj_mem_DropLocusC {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ DropLocusC :=
  ⟨sphereProj_mem_OmegaC hP, sphereProj_mem_Gr8Pi31 hP⟩

theorem sphereProj_mem_DropLocusUnion {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ DropLocusUnion :=
  ⟨sphereProj_mem_OmegaUnion hP, sphereProj_mem_Gr8Pi31 hP⟩

theorem sphereFrame_mem_OmegaHatA {P : E32} (hP : P ∈ DropSphere24) :
    sphereFrame P ∈ OmegaHatA :=
  ⟨(sphereFrame_isFrame8Pi31 hP).1, sphereProj_mem_OmegaA hP⟩

theorem sphereFrame_mem_OmegaHatB {P : E32} (hP : P ∈ DropSphere24) :
    sphereFrame P ∈ OmegaHatB :=
  ⟨(sphereFrame_isFrame8Pi31 hP).1, sphereProj_mem_OmegaB hP⟩

theorem sphereFrame_mem_OmegaHatC {P : E32} (hP : P ∈ DropSphere24) :
    sphereFrame P ∈ OmegaHatC :=
  ⟨(sphereFrame_isFrame8Pi31 hP).1, sphereProj_mem_OmegaC hP⟩

theorem sphereFrame_mem_OmegaHatUnion {P : E32} (hP : P ∈ DropSphere24) :
    sphereFrame P ∈ OmegaHatUnion :=
  ⟨(sphereFrame_isFrame8Pi31 hP).1, sphereProj_mem_OmegaUnion hP⟩

end
end MultiplicationBudget.DropUnion
