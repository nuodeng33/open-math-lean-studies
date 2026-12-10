import MAISO45ClipBranch

/-!
# O45: finite clipped integration for the sector kernels

Each signed quadrant or half-axis retains its physical density and two-ray
gain. Finite affine guards determine the sector selector and active branch.
-/

open MeasureTheory
open scoped Interval
open MAIS.O45 MAIS.O45Kernel MAIS.O45Integrals MAIS.O45ClippedArea MAIS.Planar

namespace MAIS.O45AreaKernel

noncomputable section

private def constant (a : ℝ) : PlanePolynomial := Polynomial.C (Polynomial.C a)
private def first : PlanePolynomial := Polynomial.C Polynomial.X
private def second : PlanePolynomial := Polynomial.X

@[simp] private theorem eval_constant (a x y : ℝ) : (constant a).value x y = a := by
  simp [constant, PlanePolynomial.value]

@[simp] private theorem eval_first (x y : ℝ) : first.value x y = x := by
  simp [first, PlanePolynomial.value]

@[simp] private theorem eval_second (x y : ℝ) : second.value x y = y := by
  simp [second, PlanePolynomial.value]

@[simp] private theorem eval_power (P : PlanePolynomial) (x y : ℝ) (n : ℕ) :
    (P ^ n).value x y = P.value x y ^ n := by
  exact map_pow (Polynomial.eval₂RingHom (Polynomial.evalRingHom x) y) P n

private theorem eval_mul (P Q : PlanePolynomial) (x y : ℝ) :
    (P * Q).value x y = P.value x y * Q.value x y :=
  Polynomial.eval₂_mul ..

private theorem eval_sub (P Q : PlanePolynomial) (x y : ℝ) :
    (P - Q).value x y = P.value x y - Q.value x y :=
  map_sub (Polynomial.eval₂RingHom (Polynomial.evalRingHom x) y) P Q

private theorem eval_add (P Q : PlanePolynomial) (x y : ℝ) :
    (P + Q).value x y = P.value x y + Q.value x y :=
  Polynomial.eval₂_add ..

private def signedPoint (σ η x y : ℝ) : Plane := (σ*x,η*y)

private def marginPolynomial (u : Plane) (τ σ η : ℝ) : PlanePolynomial :=
  constant (u.1*σ)*first + constant (u.2*η)*second - constant τ

private theorem eval_margin (u : Plane) (τ σ η x y : ℝ) :
    (marginPolynomial u τ σ η).value x y = dot u (signedPoint σ η x y)-τ := by
  simp [marginPolynomial, constant, first, second, PlanePolynomial.value, dot, signedPoint]
  ring

private def densityPolynomial (s : ℝ) : PlanePolynomial :=
  (constant (1-s)* (constant 1-constant (1-s)*first)) *
    (constant (1-s)* (constant 1-constant (1-s)*second))

private theorem eval_density (s x y : ℝ) :
    (densityPolynomial s).value x y = halfDensity s x * halfDensity s y := by
  simp [densityPolynomial, constant, first, second, PlanePolynomial.value, halfDensity]

private def gainPolynomial (ρ : ℝ) (P R : PlanePolynomial) (j : Fin 4) : PlanePolynomial :=
  match j.val with
  | 0 => 0
  | 1 => P^2
  | 2 => R^2
  | _ => constant ((1-ρ^2)⁻¹)*(P^2-constant (2*ρ)*P*R+R^2)

private theorem eval_gain_at_active_branch (τ σ η x y : ℝ) (u v : Plane) :
    let h := signedPoint σ η x y
    let ρ := dot u v
    let P := dot u h-τ
    let R := dot v h-τ
    (gainPolynomial ρ (marginPolynomial u τ σ η) (marginPolynomial v τ σ η)
      (pairBranch ρ P R)).value x y = twoRayGain τ u v h := by
  simp only [twoRayGain, pairBranch, pairCode]
  split_ifs
  · simp [gainPolynomial, PlanePolynomial.value, pairGain]
  · simp only [gainPolynomial, eval_power, eval_margin, pairGain]
    ring
  · simp only [gainPolynomial, eval_power, eval_margin, pairGain]
    ring
  · rw [pairGain_both_eq]
    simp only [gainPolynomial, eval_mul, eval_sub, eval_add, eval_power, eval_margin,
      eval_constant, div_eq_mul_inv]
    ring

private def signedSectorGuard {ι : Type*} (D : ι → Plane) (next : ι → ι)
    (σ η : ℝ) (j : ι) (side : Bool) : Constraint :=
  if side then ⟨-(D j).2*σ,(D j).1*η,0,false⟩
  else ⟨(D (next j)).2*σ,-(D (next j)).1*η,0,false⟩

private theorem signedSectorGuard_true {ι : Type*} (D : ι → Plane) (next : ι → ι)
    (σ η x y : ℝ) (j : ι) :
    (signedSectorGuard D next σ η j true).holds x y ↔
      0 ≤ cross (D j) (signedPoint σ η x y) := by
  simp [signedSectorGuard, Constraint.holds, Constraint.accepts, cross, signedPoint]
  ring_nf

private theorem signedSectorGuard_false {ι : Type*} (D : ι → Plane) (next : ι → ι)
    (σ η x y : ℝ) (j : ι) :
    (signedSectorGuard D next σ η j false).holds x y ↔
      0 ≤ cross (signedPoint σ η x y) (D (next j)) := by
  simp [signedSectorGuard, Constraint.holds, Constraint.accepts, cross, signedPoint]
  ring_nf

private def marginGuard (u : Plane) (τ σ η : ℝ) : Constraint :=
  ⟨u.1*σ,u.2*η,-τ,false⟩

private def differenceGuard (ρ : ℝ) (g k : Constraint) : Constraint :=
  ⟨ρ*g.a-k.a,ρ*g.b-k.b,ρ*g.c-k.c,false⟩

private theorem marginGuard_holds (u : Plane) (τ σ η x y : ℝ) :
    (marginGuard u τ σ η).holds x y ↔ 0 ≤ dot u (signedPoint σ η x y)-τ := by
  simp [marginGuard, Constraint.holds, Constraint.accepts, dot, signedPoint]
  ring_nf

private theorem differenceGuard_holds (ρ : ℝ) (g k : Constraint) (x y : ℝ) :
    (differenceGuard ρ g k).holds x y ↔ 0 ≤ ρ*(g.a*x+g.b*y+g.c)-(k.a*x+k.b*y+k.c) := by
  change 0 ≤ _ ↔ 0 ≤ _
  dsimp [differenceGuard]
  ring_nf

private def oppositeMargin (g : Constraint) : Constraint := ⟨-g.a,-g.b,-g.c,false⟩

private theorem oppositeMargin_holds (g : Constraint) (x y : ℝ) :
    (oppositeMargin g).holds x y ↔ g.a*x+g.b*y+g.c ≤ 0 := by
  unfold oppositeMargin Constraint.holds Constraint.accepts
  dsimp
  rw [show -g.a*x + -g.b*y + -g.c = -(g.a*x+g.b*y+g.c) by ring, neg_nonneg]

private def pairGuard (τ σ η : ℝ) (u v : Plane) (j : Fin 6) : Constraint :=
  let P := marginGuard u τ σ η
  let R := marginGuard v τ σ η
  let ρ := dot u v
  match j.val with
  | 0 => oppositeMargin P
  | 1 => oppositeMargin R
  | 2 => P
  | 3 => differenceGuard ρ P R
  | 4 => R
  | _ => differenceGuard ρ R P

private def quadrantGuards {ι : Type*} (D : ι → Plane) (next : ι → ι)
    (slopeX slopeY τ : ℝ) (i : ι) : (ι × Bool) ⊕ Fin 6 → Constraint :=
  Sum.elim (fun q => signedSectorGuard D next slopeX slopeY q.1 q.2)
    (pairGuard τ slopeX slopeY (D i) (D (next i)))

private def hasSector {ι : Type*} (D : ι → Plane) (next : ι → ι)
    (mask : (ι × Bool) ⊕ Fin 6 → Bool) (j : ι) : Prop :=
  if 0 ≤ cross (D j) (D (next j)) then
    mask (.inl (j,true)) = true ∧ mask (.inl (j,false)) = true
  else mask (.inl (j,true)) = true ∨ mask (.inl (j,false)) = true

private theorem hasSector_iff {ι : Type*} (D : ι → Plane) (next : ι → ι)
    (τ σ η x y : ℝ) (i j : ι) :
    hasSector D next (guardMask (quadrantGuards D next σ η τ i) x y) j ↔
      inSector (D j) (D (next j)) (signedPoint σ η x y) := by
  unfold hasSector inSector
  split_ifs <;> simp [guardMask, quadrantGuards, signedSectorGuard_true, signedSectorGuard_false]

private def branchOfMask (mask : Fin 6 → Bool) : Fin 4 :=
  if mask 0 = true ∧ mask 1 = true then 0
  else if mask 2 = true ∧ mask 3 = true then 1
  else if mask 4 = true ∧ mask 5 = true then 2
  else 3

private theorem branchOfMask_eq {ι : Type*} (D : ι → Plane) (next : ι → ι)
    (τ σ η x y : ℝ) (i : ι) :
    branchOfMask (fun j => guardMask (quadrantGuards D next σ η τ i) x y (.inr j)) =
      pairBranch (dot (D i) (D (next i))) (dot (D i) (signedPoint σ η x y)-τ)
        (dot (D (next i)) (signedPoint σ η x y)-τ) := by
  let u := D i
  let v := D (next i)
  let h := signedPoint σ η x y
  let ρ := dot u v
  let P := dot u h-τ
  let R := dot v h-τ
  let b := fun j : Fin 6 => guardMask (quadrantGuards D next σ η τ i) x y (.inr j)
  have hb (j : Fin 6) : b j = true ↔ (pairGuard τ σ η u v j).holds x y := by
    simp [b, guardMask, quadrantGuards, u, v]
  have hv (w : Plane) :
      (marginGuard w τ σ η).a*x + (marginGuard w τ σ η).b*y + (marginGuard w τ σ η).c =
        dot w h-τ := by
    unfold marginGuard dot h signedPoint
    dsimp
    ring
  have hb0 : b 0 = true ↔ P ≤ 0 := by
    rw [hb]
    change (oppositeMargin (marginGuard u τ σ η)).holds x y ↔ _
    rw [oppositeMargin_holds, hv]
  have hb1 : b 1 = true ↔ R ≤ 0 := by
    rw [hb]
    change (oppositeMargin (marginGuard v τ σ η)).holds x y ↔ _
    rw [oppositeMargin_holds, hv]
  have hb2 : b 2 = true ↔ 0 ≤ P := (hb 2).trans (marginGuard_holds u τ σ η x y)
  have hb4 : b 4 = true ↔ 0 ≤ R := (hb 4).trans (marginGuard_holds v τ σ η x y)
  have hb3 : b 3 = true ↔ R - ρ * P ≤ 0 := by
    rw [hb]
    change (differenceGuard ρ (marginGuard u τ σ η) (marginGuard v τ σ η)).holds x y ↔ _
    rw [differenceGuard_holds, hv, hv, sub_nonneg, sub_nonpos]
  have hb5 : b 5 = true ↔ P - ρ * R ≤ 0 := by
    rw [hb]
    change (differenceGuard ρ (marginGuard v τ σ η) (marginGuard u τ σ η)).holds x y ↔ _
    rw [differenceGuard_holds, hv, hv, sub_nonneg, sub_nonpos]
  change branchOfMask b = pairBranch ρ P R
  simp only [branchOfMask, pairBranch, hb0, hb1, hb2, hb3, hb4, hb5]

private def weightedPolynomials {ι : Type*} [LinearOrder ι] (weight : PlanePolynomial) (τ σ η : ℝ)
    (D : ι → Plane) (next : ι → ι) (i : ι) (mask : (ι × Bool) ⊕ Fin 6 → Bool) :
    PlanePolynomial := by
  classical
  exact if hasSector D next mask i ∧ ∀ j < i, ¬hasSector D next mask j then
    weight *
      gainPolynomial (dot (D i) (D (next i)))
        (marginPolynomial (D i) τ σ η) (marginPolynomial (D (next i)) τ σ η)
        (branchOfMask (fun j => mask (.inr j))) else 0

private theorem eval_weighted_polynomials {ι : Type*} [LinearOrder ι]
    (weight : PlanePolynomial) (τ σ η : ℝ) (D : ι → Plane)
    (next : ι → ι) (locate : Plane → ι) (i : ι)
    (hfirst : ∀ h i, locate h = i ↔ inSector (D i) (D (next i)) h ∧
      ∀ j < i, ¬inSector (D j) (D (next j)) h) (x y : ℝ) :
    (weightedPolynomials weight τ σ η D next i
        (guardMask (quadrantGuards D next σ η τ i) x y)).value x y =
      weight.value x y * sectorIntegrand τ D next locate i (signedPoint σ η x y) := by
  classical
  have he : hasSector D next (guardMask (quadrantGuards D next σ η τ i) x y) i ∧
      (∀ j < i, ¬hasSector D next (guardMask (quadrantGuards D next σ η τ i) x y) j) ↔
      locate (signedPoint σ η x y) = i := by
    rw [hfirst]
    simp only [hasSector_iff]
  unfold weightedPolynomials
  by_cases h : locate (signedPoint σ η x y) = i
  · rw [if_pos (he.mpr h), sectorIntegrand, if_pos h, branchOfMask_eq]
    rw [eval_mul, eval_gain_at_active_branch]
  · rw [if_neg (fun hc => h (he.mp hc)), sectorIntegrand, if_neg h]
    simp [PlanePolynomial.value]

private theorem eval_quadrant_polynomials {ι : Type*} [LinearOrder ι]
    (s τ σ η : ℝ) (D : ι → Plane) (next : ι → ι) (locate : Plane → ι) (i : ι)
    (hfirst : ∀ h i, locate h = i ↔ inSector (D i) (D (next i)) h ∧
      ∀ j < i, ¬inSector (D j) (D (next j)) h) (x y : ℝ) :
    (weightedPolynomials (densityPolynomial s) τ σ η D next i
        (guardMask (quadrantGuards D next σ η τ i) x y)).value x y =
      halfDensity s x * (halfDensity s y * sectorIntegrand τ D next locate i (signedPoint σ η x y)) := by
  rw [eval_weighted_polynomials _ τ σ η D next locate i hfirst, eval_density, mul_assoc]

/-- The exact finite clipping calculation for one signed quadrant. -/
def quadrantIntegral {ι : Type*} [Fintype ι] [LinearOrder ι] (s τ σ η : ℝ)
    (D : ι → Plane) (next : ι → ι) (i : ι) : ℝ :=
  maskedSquareIntegral (quadrantGuards D next σ η τ i)
    (weightedPolynomials (densityPolynomial s) τ σ η D next i)

/-- The four quadrant formulas evaluate the actual area contribution from
the canonical first-sector selector, including major and antipodal sectors. -/
theorem areaContribution_eq_quadrantIntegrals {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s τ : ℝ) (D : ι → Plane) (next : ι → ι) (locate : Plane → ι) (i : ι)
    (hfirst : ∀ h i, locate h = i ↔ inSector (D i) (D (next i)) h ∧
      ∀ j < i, ¬inSector (D j) (D (next j)) h) :
    areaContribution s (sectorIntegrand τ D next locate i) =
      (quadrantIntegral s τ 1 1 D next i + quadrantIntegral s τ 1 (-1) D next i) +
      (quadrantIntegral s τ (-1) 1 D next i + quadrantIntegral s τ (-1) (-1) D next i) := by
  classical
  let f := sectorIntegrand τ D next locate i
  have hf (σ η : ℝ) : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
      halfDensity s x * (halfDensity s y * f (signedPoint σ η x y))) =
        quadrantIntegral s τ σ η D next i := by
    unfold quadrantIntegral
    rw [← maskedSquareIntegral_eq]
    simp_rw [eval_quadrant_polynomials s τ σ η D next locate i hfirst]
    rfl
  have hi (σ η : ℝ) : IntervalIntegrable (fun x => ∫ y in (0:ℝ)..1,
        halfDensity s x * (halfDensity s y * f (signedPoint σ η x y))) volume 0 1 := by
    have hh := integrable_masked_slices (quadrantGuards D next σ η τ i)
      (weightedPolynomials (densityPolynomial s) τ σ η D next i)
    simp_rw [eval_quadrant_polynomials s τ σ η D next locate i hfirst] at hh
    exact hh
  unfold areaContribution continuousPart
  simp_rw [mul_add, ← intervalIntegral.integral_const_mul]
  have hp := intervalIntegral.integral_add (hi 1 1) (hi 1 (-1))
  have hn := intervalIntegral.integral_add (hi (-1) 1) (hi (-1) (-1))
  rw [hf 1 1, hf 1 (-1)] at hp
  rw [hf (-1) 1, hf (-1) (-1)] at hn
  simp only [signedPoint, one_mul, neg_one_mul, f] at hp hn
  rw [hp, hn]

private def axisWeight (s : ℝ) (horizontal : Bool) : PlanePolynomial :=
  constant (s^2) * (constant (1-s) *
    (constant 1-constant (1-s)*(if horizontal then first else second)))

private theorem eval_axisWeight (s x y : ℝ) (horizontal : Bool) :
    (axisWeight s horizontal).value x y =
      s^2 * halfDensity s (if horizontal then x else y) := by
  cases horizontal <;> simp [axisWeight, eval_mul, eval_sub, halfDensity]

/-- A half-axis can use the same finite guard calculation with a constant
dummy coordinate and only one copy of the continuous density. -/
def axisIntegral {ι : Type*} [Fintype ι] [LinearOrder ι] (s τ direction : ℝ)
    (horizontal : Bool) (D : ι → Plane) (next : ι → ι) (i : ι) : ℝ :=
  let σ := if horizontal then direction else 0
  let η := if horizontal then 0 else direction
  maskedSquareIntegral (quadrantGuards D next σ η τ i)
    (weightedPolynomials (axisWeight s horizontal) τ σ η D next i)

theorem axisIntegral_eq {ι : Type*} [Fintype ι] [LinearOrder ι] (s τ direction : ℝ)
    (horizontal : Bool) (D : ι → Plane) (next : ι → ι) (locate : Plane → ι) (i : ι)
    (hfirst : ∀ h i, locate h = i ↔ inSector (D i) (D (next i)) h ∧
      ∀ j < i, ¬inSector (D j) (D (next j)) h) :
    axisIntegral s τ direction horizontal D next i =
      ∫ t in (0:ℝ)..1, s^2 * halfDensity s t * sectorIntegrand τ D next locate i
        (if horizontal then (direction*t,0) else (0,direction*t)) := by
  unfold axisIntegral
  rw [← maskedSquareIntegral_eq]
  simp_rw [eval_weighted_polynomials _ τ _ _ D next locate i hfirst, eval_axisWeight]
  cases horizontal <;> simp [signedPoint, intervalIntegral.integral_const]

theorem axialContribution_eq_axisIntegrals {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s τ : ℝ) (D : ι → Plane) (next : ι → ι) (locate : Plane → ι) (i : ι)
    (hfirst : ∀ h i, locate h = i ↔ inSector (D i) (D (next i)) h ∧
      ∀ j < i, ¬inSector (D j) (D (next j)) h) :
    axialContribution s (sectorIntegrand τ D next locate i) =
      (axisIntegral s τ 1 true D next i + axisIntegral s τ (-1) true D next i) +
      (axisIntegral s τ 1 false D next i + axisIntegral s τ (-1) false D next i) := by
  simp only [axisIntegral_eq s τ _ _ D next locate i hfirst, if_true,
    Bool.false_eq_true, if_false, one_mul, neg_one_mul]
  unfold axialContribution continuousPart
  simp_rw [mul_add, ← intervalIntegral.integral_const_mul, mul_assoc]

/-- All eight contributions to the sector kernel expressed as finite
clipping calculations. The sector selector still assigns each half-ray
exactly once. -/
def evaluatedKernel {ι : Type*} [Fintype ι] [LinearOrder ι] (s τ : ℝ)
    (D : ι → Plane) (next : ι → ι) (i : ι) : ℝ :=
  ((axisIntegral s τ 1 true D next i + axisIntegral s τ (-1) true D next i) +
   (axisIntegral s τ 1 false D next i + axisIntegral s τ (-1) false D next i)) +
  ((quadrantIntegral s τ 1 1 D next i + quadrantIntegral s τ 1 (-1) D next i) +
   (quadrantIntegral s τ (-1) 1 D next i + quadrantIntegral s τ (-1) (-1) D next i))

/-- With a cyclic cover, the original physical population gain equals the
sum of finite clipped evaluations of the sector kernels. -/
theorem populationGain_eq_sum_evaluatedKernels
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {s τ : ℝ} (hτ : 0 < τ) (D : ι → Plane) (hD : ∀ i, unit (D i))
    (next : ι → ι) (distinct : ∀ i, D i ≠ D (next i))
    (adjacent : ∀ i k, outsideSector (D i) (D (next i)) (D k))
    (cover : ∀ h, ∃ i, inSector (D i) (D (next i)) h) :
    populationGain s τ D = ∑ i, evaluatedKernel s τ D next i := by
  obtain ⟨locate, hcover, hmeas, _, hfirst⟩ :=
    exists_sector_selector_ray_first D next cover
  rw [populationGain_eq_sum_sectorKernel_measurable hτ hD next locate distinct adjacent hcover hmeas]
  apply Finset.sum_congr rfl
  intro i _
  rw [sectorKernel_eq_axial_add_area s hτ.le D next locate i (hmeas i),
    axialContribution_eq_axisIntegrals s τ D next locate i hfirst,
    areaContribution_eq_quadrantIntegrals s τ D next locate i hfirst]
  rfl

/-- Every population optimizer in the subcritical parameter range admits
the clipped-area evaluation, including all recovery ties. -/
theorem optimalDictionary_eq_sum_evaluatedKernels
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hd : 2 ≤ Fintype.card ι) {s τ : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2)
    (D : ι → Plane) (hD : admissible D)
    (hmax : ∀ E : ι → Plane, admissible E → populationGain s τ E ≤ populationGain s τ D) :
    ∃ next : ι → ι, populationGain s τ D = ∑ i, evaluatedKernel s τ D next i := by
  obtain ⟨hunit, hinj⟩ := MAIS.O45OptimalDictionaries.optimalDictionary_distinct_unit hs hs' hτ hτ' D hD hmax
  obtain ⟨next, hdist, hadj, hcover⟩ :=
    MAIS.O45CyclicCover.finite_unit_dictionary_cyclic_cover D hunit hinj hd
  exact ⟨next, populationGain_eq_sum_evaluatedKernels hτ D hunit next hdist hadj hcover⟩


section Symbolic

open MAIS.PolynomialBranches MAIS.O45StripArithmetic MAIS.O45ClipBranch

abbrev SymbolicPlane (κ : Type*) := Expr κ × Expr κ

def specializePlane {κ : Type*} (env : κ → ℝ) (p : SymbolicPlane κ) : Plane :=
  (p.1.eval env, p.2.eval env)

private def symbolicDot {κ : Type*} (u v : SymbolicPlane κ) : Expr κ := u.1*v.1 + u.2*v.2
private def symbolicCross {κ : Type*} (u v : SymbolicPlane κ) : Expr κ := u.1*v.2 - u.2*v.1

@[simp] private theorem eval_symbolicDot {κ : Type*} (env : κ → ℝ) (u v : SymbolicPlane κ) :
    (symbolicDot u v).eval env = dot (specializePlane env u) (specializePlane env v) := by
  simp [symbolicDot, specializePlane, dot]

@[simp] private theorem eval_symbolicCross {κ : Type*} (env : κ → ℝ) (u v : SymbolicPlane κ) :
    (symbolicCross u v).eval env = cross (specializePlane env u) (specializePlane env v) := by
  simp [symbolicCross, specializePlane, cross]

private def symbolicSectorGuard {κ ι : Type*} (D : ι → SymbolicPlane κ) (next : ι → ι)
    (σ η : Expr κ) (j : ι) (side : Bool) : Guard κ :=
  if side then ⟨-(D j).2*σ,(D j).1*η,0,false⟩
  else ⟨(D (next j)).2*σ,-(D (next j)).1*η,0,false⟩

private theorem real_symbolicSectorGuard {κ ι : Type*} (env : κ → ℝ) (D : ι → SymbolicPlane κ)
    (next : ι → ι) (σ η : Expr κ) (i : ι) (side : Bool) :
    (symbolicSectorGuard D next σ η i side).real env =
      signedSectorGuard (specializePlane env ∘ D) next (σ.eval env) (η.eval env) i side := by
  cases side <;> simp [symbolicSectorGuard, Guard.real, signedSectorGuard, specializePlane]

private def symbolicMargin {κ : Type*} (u : SymbolicPlane κ) (τ σ η : Expr κ) : Guard κ :=
  ⟨u.1*σ,u.2*η,-τ,false⟩

private def symbolicDifference {κ : Type*} (ρ : Expr κ) (g k : Guard κ) : Guard κ :=
  ⟨ρ*g.a-k.a,ρ*g.b-k.b,ρ*g.c-k.c,false⟩

private def symbolicOpposite {κ : Type*} (g : Guard κ) : Guard κ := ⟨-g.a,-g.b,-g.c,false⟩

private def symbolicPairGuard {κ : Type*} (τ σ η : Expr κ) (u v : SymbolicPlane κ) (j : Fin 6) : Guard κ :=
  let P := symbolicMargin u τ σ η
  let R := symbolicMargin v τ σ η
  let ρ := symbolicDot u v
  match j.val with
  | 0 => symbolicOpposite P
  | 1 => symbolicOpposite R
  | 2 => P
  | 3 => symbolicDifference ρ P R
  | 4 => R
  | _ => symbolicDifference ρ R P

private theorem real_symbolicPairGuard {κ : Type*} (env : κ → ℝ) (τ σ η : Expr κ)
    (u v : SymbolicPlane κ) (j : Fin 6) :
    (symbolicPairGuard τ σ η u v j).real env =
      pairGuard (τ.eval env) (σ.eval env) (η.eval env) (specializePlane env u) (specializePlane env v) j := by
  fin_cases j <;> simp [symbolicPairGuard, symbolicMargin, symbolicDifference, symbolicOpposite,
    Guard.real, pairGuard, marginGuard, differenceGuard, oppositeMargin, specializePlane]

private def symbolicQuadrantGuards {κ ι : Type*} (D : ι → SymbolicPlane κ) (next : ι → ι)
    (σ η τ : Expr κ) (i : ι) : (ι × Bool) ⊕ Fin 6 → Guard κ :=
  Sum.elim (fun q => symbolicSectorGuard D next σ η q.1 q.2)
    (symbolicPairGuard τ σ η (D i) (D (next i)))

private theorem real_symbolicQuadrantGuards {κ ι : Type*} (env : κ → ℝ) (D : ι → SymbolicPlane κ)
    (next : ι → ι) (σ η τ : Expr κ) (i : ι) :
    (fun j => (symbolicQuadrantGuards D next σ η τ i j).real env) =
      quadrantGuards (specializePlane env ∘ D) next (σ.eval env) (η.eval env) (τ.eval env) i := by
  funext j
  cases j <;> simp [symbolicQuadrantGuards, quadrantGuards, real_symbolicSectorGuard, real_symbolicPairGuard]

private def marginTerms {κ : Type*} (u : SymbolicPlane κ) (τ σ η : Expr κ) : List (Term κ) :=
  Terms.sub (Terms.mul (Terms.constant (u.1*σ)) Terms.first ++
    Terms.mul (Terms.constant (u.2*η)) Terms.second) (Terms.constant τ)

@[simp] private theorem polynomial_marginTerms {κ : Type*} (env : κ → ℝ)
    (u : SymbolicPlane κ) (τ σ η : Expr κ) :
    polynomial (marginTerms u τ σ η) env =
      marginPolynomial (specializePlane env u) (τ.eval env) (σ.eval env) (η.eval env) := by
  simp [marginTerms, marginPolynomial, specializePlane, constant, first, second]

private def gainTerms {κ : Type*} (ρ : Expr κ) (P R : List (Term κ)) (j : Fin 4) : List (Term κ) :=
  match j.val with
  | 0 => []
  | 1 => Terms.square P
  | 2 => Terms.square R
  | _ => Terms.mul (Terms.constant (1 / (1 - ρ*ρ)))
    (Terms.sub (Terms.square P) (Terms.mul (Terms.mul (Terms.constant ((1+1)*ρ)) P) R) ++ Terms.square R)

private theorem polynomial_gainTerms {κ : Type*} (env : κ → ℝ) (ρ : Expr κ)
    (P R : List (Term κ)) (j : Fin 4) :
    polynomial (gainTerms ρ P R j) env = gainPolynomial (ρ.eval env) (polynomial P env) (polynomial R env) j := by
  fin_cases j
  · simp [gainTerms, gainPolynomial, polynomial]
  all_goals simp [gainTerms, gainPolynomial, constant, pow_two, one_add_one_eq_two]

private def densityTerms {κ : Type*} (s : Expr κ) : List (Term κ) :=
  let q := 1-s
  let one := Terms.constant 1
  Terms.mul (Terms.mul (Terms.constant q) (Terms.sub one (Terms.mul (Terms.constant q) Terms.first)))
    (Terms.mul (Terms.constant q) (Terms.sub one (Terms.mul (Terms.constant q) Terms.second)))

@[simp] private theorem polynomial_densityTerms {κ : Type*} (env : κ → ℝ) (s : Expr κ) :
    polynomial (densityTerms s) env = densityPolynomial (s.eval env) := by
  simp [densityTerms, densityPolynomial, constant, first, second]

private def axisTerms {κ : Type*} (s : Expr κ) (horizontal : Bool) : List (Term κ) :=
  let q := 1-s
  Terms.mul (Terms.constant (s*s)) (Terms.mul (Terms.constant q) (Terms.sub (Terms.constant 1)
    (Terms.mul (Terms.constant q) (if horizontal then Terms.first else Terms.second))))

@[simp] private theorem polynomial_axisTerms {κ : Type*} (env : κ → ℝ) (s : Expr κ) (horizontal : Bool) :
    polynomial (axisTerms s horizontal) env = axisWeight (s.eval env) horizontal := by
  cases horizontal <;> simp [axisTerms, axisWeight, constant, first, second, pow_two]

private def shortSectors {κ ι : Type*} [Fintype ι] (D : ι → SymbolicPlane κ) (next : ι → ι) :
    SignTree κ (ι → Bool) :=
  SignTree.sequenceFinite fun i => (symbolicCross (D i) (D (next i))).signTree.bind
    fun s => .leaf (decide (s ≠ -1))

private theorem run_shortSectors {κ ι : Type*} [Fintype ι] (env : κ → ℝ)
    (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) :
    ((shortSectors D next).run env) i = true ↔
      0 ≤ cross (specializePlane env (D i)) (specializePlane env (D (next i))) := by
  simp [shortSectors, sign_eq_neg_one_iff]

private def inMaskSector {ι : Type*} (short : ι → Bool) (mask : (ι × Bool) ⊕ Fin 6 → Bool) (i : ι) : Prop :=
  if short i then mask (.inl (i,true)) = true ∧ mask (.inl (i,false)) = true
  else mask (.inl (i,true)) = true ∨ mask (.inl (i,false)) = true

private def weightedTerms {κ ι : Type*} [LinearOrder ι] (weight : List (Term κ)) (τ σ η : Expr κ)
    (D : ι → SymbolicPlane κ) (next : ι → ι) (short : ι → Bool) (i : ι)
    (mask : (ι × Bool) ⊕ Fin 6 → Bool) : List (Term κ) := by
  classical
  exact if inMaskSector short mask i ∧ ∀ j < i, ¬inMaskSector short mask j then
    Terms.mul weight (gainTerms (symbolicDot (D i) (D (next i))) (marginTerms (D i) τ σ η)
      (marginTerms (D (next i)) τ σ η) (branchOfMask (fun j => mask (.inr j)))) else []

private theorem polynomial_weightedTerms {κ ι : Type*} [Fintype ι] [LinearOrder ι] (env : κ → ℝ)
    (weight : List (Term κ)) (τ σ η : Expr κ) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι)
    (mask : (ι × Bool) ⊕ Fin 6 → Bool) :
    polynomial (weightedTerms weight τ σ η D next ((shortSectors D next).run env) i mask) env =
      weightedPolynomials (polynomial weight env) (τ.eval env) (σ.eval env) (η.eval env)
        (specializePlane env ∘ D) next i mask := by
  classical
  have h (j) : inMaskSector ((shortSectors D next).run env) mask j ↔
      hasSector (specializePlane env ∘ D) next mask j := by
    simp only [inMaskSector, hasSector, Function.comp_apply, run_shortSectors]
  simp only [weightedTerms, weightedPolynomials, h]
  split_ifs
  · rw [Terms.polynomial_mul, polynomial_gainTerms]
    simp
  · rfl

private def weightedTree {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (weight : List (Term κ)) (τ σ η : Expr κ)
    (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) : SignTree κ (Expr κ) :=
  (shortSectors D next).bind fun short =>
    maskedSquareTree (symbolicQuadrantGuards D next σ η τ i)
      (weightedTerms weight τ σ η D next short i)

private theorem weightedTree_correct {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (env : κ → ℝ) (weight : List (Term κ)) (τ σ η : Expr κ)
    (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) :
    ((weightedTree weight τ σ η D next i).run env).eval env =
      maskedSquareIntegral
        (quadrantGuards (specializePlane env ∘ D) next (σ.eval env) (η.eval env) (τ.eval env) i)
        (weightedPolynomials (polynomial weight env) (τ.eval env) (σ.eval env) (η.eval env)
          (specializePlane env ∘ D) next i) := by
  simp only [weightedTree, SignTree.run_bind, maskedSquareTree_correct, real_symbolicQuadrantGuards]
  congr 1
  funext mask
  exact polynomial_weightedTerms env weight τ σ η D next i mask

private def quadrantTree {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (s τ σ η : Expr κ) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) : SignTree κ (Expr κ) :=
  weightedTree (densityTerms s) τ σ η D next i

private theorem quadrantTree_correct {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (env : κ → ℝ) (s τ σ η : Expr κ) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) :
    ((quadrantTree s τ σ η D next i).run env).eval env =
      quadrantIntegral (s.eval env) (τ.eval env) (σ.eval env) (η.eval env) (specializePlane env ∘ D) next i := by
  simp [quadrantTree, quadrantIntegral, weightedTree_correct]

private def axisTree {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (s τ direction : Expr κ) (horizontal : Bool) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) :
    SignTree κ (Expr κ) :=
  let σ := if horizontal then direction else 0
  let η := if horizontal then 0 else direction
  weightedTree (axisTerms s horizontal) τ σ η D next i

private theorem axisTree_correct {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (env : κ → ℝ) (s τ direction : Expr κ) (horizontal : Bool) (D : ι → SymbolicPlane κ)
    (next : ι → ι) (i : ι) :
    ((axisTree s τ direction horizontal D next i).run env).eval env =
      axisIntegral (s.eval env) (τ.eval env) (direction.eval env) horizontal (specializePlane env ∘ D) next i := by
  cases horizontal <;> simp [axisTree, axisIntegral, weightedTree_correct]

private def addTrees {κ : Type*} (a b : SignTree κ (Expr κ)) : SignTree κ (Expr κ) :=
  a.bind fun x => b.bind fun y => .leaf (x+y)

@[simp] private theorem eval_addTrees {κ : Type*} (env : κ → ℝ) (a b : SignTree κ (Expr κ)) :
    ((addTrees a b).run env).eval env = (a.run env).eval env + (b.run env).eval env := by
  simp [addTrees]

/-- Rational arithmetic and polynomial sign tests for the four axial and
four area contributions of one sector. -/
def evaluatedKernelTree {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (s τ : Expr κ) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) : SignTree κ (Expr κ) :=
  let axis direction horizontal := axisTree s τ direction horizontal D next i
  let area σ η := quadrantTree s τ σ η D next i
  addTrees (addTrees (addTrees (axis 1 true) (axis (-1) true)) (addTrees (axis 1 false) (axis (-1) false)))
    (addTrees (addTrees (area 1 1) (area 1 (-1))) (addTrees (area (-1) 1) (area (-1) (-1))))

theorem evaluatedKernelTree_correct {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (env : κ → ℝ) (s τ : Expr κ) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) :
    ((evaluatedKernelTree s τ D next i).run env).eval env =
      evaluatedKernel (s.eval env) (τ.eval env) (specializePlane env ∘ D) next i := by
  simp [evaluatedKernelTree, evaluatedKernel, axisTree_correct, quadrantTree_correct]


end Symbolic

end

#print axioms MAIS.O45AreaKernel.areaContribution_eq_quadrantIntegrals
#print axioms MAIS.O45AreaKernel.axialContribution_eq_axisIntegrals
#print axioms MAIS.O45AreaKernel.populationGain_eq_sum_evaluatedKernels
#print axioms MAIS.O45AreaKernel.optimalDictionary_eq_sum_evaluatedKernels

end MAIS.O45AreaKernel

#print axioms MAIS.O45AreaKernel.evaluatedKernelTree_correct
