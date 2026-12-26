module

public import MAISO45

@[expose] public section

/-!
# O45: the population gain as a sum of sector kernels

This module passes from the pointwise adjacent-atom theorem to the sum of
population gains over a chosen partition into cyclic sectors. The piecewise
integral evaluation is a separate step.
-/

open MeasureTheory
open scoped Interval BigOperators

namespace MAIS.O45Kernel

open MAIS.O45 MAIS.Planar

noncomputable section

/-- Integrability of both continuous parts of one sparse difference law. -/
def DifferenceIntegrable (s : ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun x => halfDensity s x * f x) volume 0 1 ∧
    IntervalIntegrable (fun x => halfDensity s x * f (-x)) volume 0 1

/-- Linearity of the full one-coordinate operator, including its atom. -/
theorem differenceExpectation_sum {ι : Type*} [Fintype ι] (s : ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i, DifferenceIntegrable s (f i)) :
    differenceExpectation s (fun x => ∑ i, f i x) = ∑ i, differenceExpectation s (f i) := by
  unfold differenceExpectation
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hf i).1),
    intervalIntegral.integral_finsetSum (fun i _ => (hf i).2)]
  simp only [Finset.sum_add_distrib]

/-- A part of the input plane contributes its two-atom gain at the
points assigned to it. A disjoint assignment accounts for axial mass once. -/
def sectorIntegrand {ι : Type*} [DecidableEq ι] (τ : ℝ) (D : ι → Plane)
    (next : ι → ι) (locate : Plane → ι) (i : ι) (h : Plane) : ℝ :=
  if locate h = i then twoRayGain τ (D i) (D (next i)) h else 0

/-- A sector kernel integrates the restricted two-atom gain against the
same product difference law as the original objective. -/
def sectorKernel {ι : Type*} [DecidableEq ι] (s τ : ℝ) (D : ι → Plane)
    (next : ι → ι) (locate : Plane → ι) (i : ι) : ℝ :=
  differenceExpectation s (fun x => differenceExpectation s
    (fun y => sectorIntegrand τ D next locate i (x, y)))

/-- An adjacent-sector assignment decomposes the population gain as the sum
of its local kernels, without double counting the atom or axial boundaries.
The section integrability hypotheses concern the explicit local functions,
not the supremum defining the original global dictionary gain. -/
theorem populationGain_eq_sum_sectorKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s τ : ℝ} {D : ι → Plane} (hτ : 0 < τ) (hD : ∀ i, unit (D i))
    (next : ι → ι) (locate : Plane → ι)
    (distinct : ∀ i, D i ≠ D (next i))
    (adjacent : ∀ i k, outsideSector (D i) (D (next i)) (D k))
    (cover : ∀ h, inSector (D (locate h)) (D (next (locate h))) h)
    (inner : ∀ i x, DifferenceIntegrable s (fun y => sectorIntegrand τ D next locate i (x, y)))
    (outer : ∀ i, DifferenceIntegrable s (fun x => differenceExpectation s
      (fun y => sectorIntegrand τ D next locate i (x, y)))) :
    populationGain s τ D = ∑ i, sectorKernel s τ D next locate i := by
  have hpoint (h : Plane) : dictionaryGain τ D h =
      ∑ i, sectorIntegrand τ D next locate i h := by
    rw [dictionaryGain_eq_twoRayGain hτ hD (distinct (locate h)) (cover h)
      (adjacent (locate h)), Finset.sum_eq_single (locate h)]
    · simp [sectorIntegrand]
    · intro i _ hi
      simp [sectorIntegrand, hi.symm]
    · simp
  calc
    populationGain s τ D = differenceExpectation s (fun x =>
        differenceExpectation s (fun y => ∑ i, sectorIntegrand τ D next locate i (x, y))) := by
      unfold populationGain
      simp_rw [hpoint]
    _ = differenceExpectation s (fun x =>
        ∑ i, differenceExpectation s (fun y => sectorIntegrand τ D next locate i (x, y))) := by
      congr 1
      funext x
      exact differenceExpectation_sum s _ (fun i => inner i x)
    _ = ∑ i, sectorKernel s τ D next locate i := by
      exact differenceExpectation_sum s _ outer

private theorem beta_monomial (i j : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ j) =
      (i.factorial : ℝ) * j.factorial / (i + j + 1).factorial := by
  induction i generalizing j with
  | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add]
      rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ j) 1,
        sub_self, sub_zero, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
      have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      field_simp
  | succ i hi =>
      let A := fun x : ℝ => x ^ (i + 1) * (1 - x) ^ (j + 1)
      have hd (x : ℝ) : HasDerivAt A
          ((i + 1 : ℝ) * (x ^ i * (1 - x) ^ (j + 1)) -
            (j + 1 : ℝ) * (x ^ (i + 1) * (1 - x) ^ j)) x := by
        have hu : HasDerivAt (fun x : ℝ => x ^ (i + 1)) ((i + 1 : ℝ) * x ^ i) x := by
          simpa using hasDerivAt_pow (i + 1) x
        have hv : HasDerivAt (fun x : ℝ => (1 - x) ^ (j + 1))
            (-(j + 1 : ℝ) * (1 - x) ^ j) x := by
          convert (((hasDerivAt_id x).const_sub (1 : ℝ)).pow (j + 1)) using 1
          · funext t; simp [Pi.pow_apply]
          · simp [id_eq]; ring
        convert hu.mul hv using 1
        ring
      have hInt (m n : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ m * (1 - x) ^ n) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have he : (i + 1 : ℝ) * (∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ (j + 1)) -
          (j + 1 : ℝ) * (∫ x in (0 : ℝ)..1, x ^ (i + 1) * (1 - x) ^ j) = 0 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hd x) (((hInt i (j + 1)).const_mul _).sub ((hInt (i + 1) j).const_mul _))
        rw [intervalIntegral.integral_sub ((hInt i (j + 1)).const_mul _)
          ((hInt (i + 1) j).const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at h
        simpa [A] using h
      rw [hi (j + 1)] at he
      rw [show i + (j + 1) + 1 = i + 1 + j + 1 by omega] at he
      have hj : (j + 1 : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hj
      have hcalc : (j + 1 : ℝ) * ((↑(i + 1).factorial : ℝ) * ↑j.factorial /
          ↑(i + 1 + j + 1).factorial) =
          (i + 1 : ℝ) * ((↑i.factorial : ℝ) * ↑(j + 1).factorial /
          ↑(i + 1 + j + 1).factorial) := by
        rw [Nat.factorial_succ i, Nat.factorial_succ j]
        push_cast
        ring
      rw [hcalc]
      linarith only [he]

/-- Reference triangle monomial integral used after affine triangulation. -/
theorem reference_triangle_monomial (i j : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), x ^ i * y ^ j) =
      (i.factorial : ℝ) * j.factorial / (i + j + 2).factorial := by
  have h (x : ℝ) : (∫ y in (0 : ℝ)..(1 - x), x ^ i * y ^ j) =
      (x ^ i * (1 - x) ^ (j + 1)) / (j + 1 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero j), sub_zero]
    rw [mul_div_assoc]
  simp_rw [h]
  rw [intervalIntegral.integral_div, beta_monomial, show i + (j + 1) + 1 = i + j + 2 by omega,
    Nat.factorial_succ j]
  push_cast
  field_simp

end

#print axioms MAIS.O45Kernel.differenceExpectation_sum
#print axioms MAIS.O45Kernel.populationGain_eq_sum_sectorKernel
#print axioms MAIS.O45Kernel.reference_triangle_monomial

end MAIS.O45Kernel
