import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/- Excerpts adapted from MaxwellCalkin/blank-check, commit
3ae72d9695017c2a0e1aca062873ba51000756b2, formal/MAIS_O47*.lean.
Original authors note AI assistance (Claude). Selected statements and
proofs ported for Lean 4.24.0; unrelated orbit and symmetry code omitted.
MIT License

Copyright (c) 2026 Integral Ascent

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace IntegralAscent.MAIS.O47

open MeasureTheory Matrix

/-! ## The data -/

/-- Print (A4, "Sparse feature distribution"): a coordinate is `0` with
probability `S` and `Uniform[0,1]` with probability `1 - S`.

As a measure on `ℝ`: `S • δ₀ + (1 - S) • (Lebesgue restricted to [0,1])`.
`ENNReal.ofReal` sends negative reals to `0`, so outside `0 ≤ S ≤ 1` this is not
the printed law; every statement below fixes `S` or assumes `0 ≤ S < 1`, which
is print's own range `S ∈ [0,1)`. -/
noncomputable def coordLaw (S : ℝ) : Measure ℝ :=
  ENNReal.ofReal S • Measure.dirac 0 +
    ENNReal.ofReal (1 - S) • (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Print: the law `𝒟_{m,S}` of `x ∈ ℝᵐ` "whose coordinates are independent",
each with the coordinate law. Independence is the product measure. -/
noncomputable def dataLaw (m : ℕ) (S : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => coordLaw S

/-! ## The model -/

/-- Print: "a matrix `W ∈ ℝ^{n×m}` … and a vector `b ∈ ℝᵐ`". -/
abbrev Params (n m : ℕ) : Type := Matrix (Fin n) (Fin m) ℝ × (Fin m → ℝ)

/-- Print: `f_{W,b}(x) = ReLU(WᵀW x + b) ∈ ℝᵐ`, the rectifier taken
coordinatewise. -/
noncomputable def network {n m : ℕ} (p : Params n m) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i => max (((p.1ᵀ * p.1) *ᵥ x + p.2) i) 0

/-- Print: the task loss `L_{m,n,S}(W,b) = 𝔼_{x∼𝒟} ‖x − f_{W,b}(x)‖₂²`.

The squared Euclidean norm is written out as a sum of squares, so no choice of
norm on `Fin m → ℝ` enters. The expectation is a Bochner integral, which
returns `0` on a non-integrable function; the integrand here is continuous and
the law is supported on the compact cube `[0,1]ᵐ`, so that branch is excluded by
`integrable_dataLaw` below (applied e.g. in `taskLoss_lower_bound`). -/
noncomputable def taskLoss {n m : ℕ} (S : ℝ) (p : Params n m) : ℝ :=
  ∫ x, ∑ i, (x i - network p x i) ^ 2 ∂(dataLaw m S)

/-- Print (A4, "Coherence and interference", and the O47 page):
`R(W) = ∑_{i≠j} ⟨W_i, W_j⟩²`, where `W_i` is the `i`-th column.

The sum is over ordered pairs, as `∑_{i≠j}` reads and as issue #37 takes it, so
each unordered pair is counted twice. The choice matters to the claim: it sets
the scale of `λ`. -/
noncomputable def interference {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (W.col i ⬝ᵥ W.col j) ^ 2

/-- Print: the objective `L + λR`. At `λ = 0` this is `L`, up to `0 * R`. -/
noncomputable def objective {n m : ℕ} (S lam : ℝ) (p : Params n m) : ℝ :=
  taskLoss S p + lam * interference p.1


/-- The `argmin` of the objective over all parameters. -/
def argminSet {n m : ℕ} (S lam : ℝ) : Set (Params n m) :=
  {p | ∀ q : Params n m, objective S lam p ≤ objective S lam q}


/-- Issue #37's variance of one coordinate, `v = (1 − S)(1 + 3S)/12`. -/
noncomputable def coordVar (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12


/-! ## The coordinate law -/

/-- For `0 ≤ S ≤ 1` the coordinate law has total mass `1`. -/
theorem coordLaw_univ {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) : coordLaw S Set.univ = 1 := by
  have h : ENNReal.ofReal S + ENNReal.ofReal (1 - S) = 1 := by
    rw [← ENNReal.ofReal_add h0 (by linarith)]; simp
  simpa [coordLaw] using h

/-- The integral of a continuous function against the coordinate law. -/
theorem integral_coordLaw {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(coordLaw S) = S * f 0 + (1 - S) * ∫ x in (0 : ℝ)..1, f x := by
  have hd : Integrable f (ENNReal.ofReal S • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hr : Integrable f (ENNReal.ofReal (1 - S) • volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    Integrable.smul_measure (hf.continuousOn.integrableOn_compact isCompact_Icc)
      ENNReal.ofReal_ne_top
  rw [coordLaw, integral_add_measure hd hr, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp [smul_eq_mul]

/-- The mean of a coordinate is `(1 - S) / 2`, issue #37's `μ`. -/
theorem coordLaw_mean {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    ∫ x, x ∂(coordLaw S) = (1 - S) / 2 := by
  rw [integral_coordLaw h0 h1 (f := fun x => x) continuous_id, integral_id]; ring

/-- The variance of a coordinate is `coordVar S = (1 - S)(1 + 3S)/12`, issue
#37's `v`, written as the second moment about the mean. -/
theorem coordLaw_variance {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    ∫ x, (x - (1 - S) / 2) ^ 2 ∂(coordLaw S) = coordVar S := by
  rw [integral_coordLaw h0 h1 (by fun_prop),
    intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow, coordVar]
  ring

/-! ## The group action leaves the penalty alone -/

/-- The penalty in terms of the Gram matrix `Wᵀ W`. -/
theorem interference_eq_gram {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    interference W = ∑ i, ∑ j, if i = j then 0 else ((Wᵀ * W) i j) ^ 2 := by
  rfl


/-! ## The data law is a probability measure carried by the cube -/

instance coordLaw_isFinite (S : ℝ) : IsFiniteMeasure (coordLaw S) :=
  ⟨by simp [coordLaw, Real.volume_Icc, ENNReal.add_lt_top]⟩

instance coordLaw_isProb {S : ℝ} [Fact (0 ≤ S)] [Fact (S ≤ 1)] :
    IsProbabilityMeasure (coordLaw S) :=
  ⟨coordLaw_univ (Fact.out) (Fact.out)⟩

/-- Almost every draw from the coordinate law lies in `[0,1]`. -/
theorem coordLaw_ae_Icc (S : ℝ) : ∀ᵐ x ∂(coordLaw S), x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [coordLaw, ae_add_measure_iff]
  constructor
  · refine Measure.ae_smul_measure ?_ _
    exact (ae_dirac_iff (measurableSet_Icc (a := (0 : ℝ)) (b := 1))).2 (by simp)
  · exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- Almost every draw from the data law lies in the cube `[0,1]ᵐ`. -/
theorem dataLaw_ae_cube (m : ℕ) (S : ℝ) :
    ∀ᵐ x ∂(dataLaw m S), x ∈ Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
  have h : ∀ i : Fin m, ∀ᵐ x ∂(dataLaw m S), x i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    Measure.tendsto_eval_ae_ae.eventually (coordLaw_ae_Icc S)
  filter_upwards [ae_all_iff.2 h] with x hx
  exact Set.mem_univ_pi.2 hx

/-- A continuous function is integrable against the data law, for `0 ≤ S ≤ 1`. -/
theorem integrable_dataLaw {m : ℕ} {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) : Integrable f (dataLaw m S) := by
  have : Fact (0 ≤ S) := ⟨h0⟩
  have : Fact (S ≤ 1) := ⟨h1⟩
  have hK : IsCompact (Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : IsProbabilityMeasure (dataLaw m S) := by unfold dataLaw; infer_instance
  have h := hf.continuousOn.integrableOn_compact (μ := dataLaw m S) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (dataLaw_ae_cube m S)] at h


end IntegralAscent.MAIS.O47
