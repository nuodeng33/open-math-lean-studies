import O44Model
import Mathlib.Analysis.InnerProductSpace.Trace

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

/-! ## The first step of issue #37, Section 1 -/

/-- Issue #37: for `0 ≤ a ≤ 1` and `g(x) = x − (a x + z)₊`, if `y ≤ x` then
`g(x) − g(y) ≥ (1 − a)(x − y)`. -/
theorem residual_increment {a z x y : ℝ} (ha0 : 0 ≤ a) (hxy : y ≤ x) :
    (1 - a) * (x - y) ≤ (x - max (a * x + z) 0) - (y - max (a * y + z) 0) := by
  have h : max (a * x + z) 0 - max (a * y + z) 0 ≤ a * (x - y) := by
    have hmul : a * y ≤ a * x := mul_le_mul_of_nonneg_left hxy ha0
    rcases le_total (a * x + z) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_right (by linarith)]
      nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hxy)]
    · rw [max_eq_left hx]
      have := le_max_left (a * y + z) 0
      linarith
  linarith

/-- The same, squared and without an order on `x` and `y`: this is the
pointwise inequality under issue #37's
`Var(g(X)) = ½ 𝔼(g(X) − g(X'))² ≥ (1 − a)² Var(X)`. It needs `a ≤ 1`. -/
theorem residual_increment_sq {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x y : ℝ) :
    (1 - a) ^ 2 * (x - y) ^ 2 ≤
      ((x - max (a * x + z) 0) - (y - max (a * y + z) 0)) ^ 2 := by
  have key : ∀ x y : ℝ, y ≤ x → (1 - a) ^ 2 * (x - y) ^ 2 ≤
      ((x - max (a * x + z) 0) - (y - max (a * y + z) 0)) ^ 2 := by
    intro x y hxy
    have h1 := residual_increment (z := z) ha0 hxy
    have h2 : 0 ≤ (1 - a) * (x - y) := mul_nonneg (by linarith) (by linarith)
    calc (1 - a) ^ 2 * (x - y) ^ 2 = ((1 - a) * (x - y)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ h2 h1 2
  rcases le_total y x with h | h
  · exact key x y h
  · have := key y x h
    calc (1 - a) ^ 2 * (x - y) ^ 2 = (1 - a) ^ 2 * (y - x) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- A continuous function is integrable against the coordinate law. -/
theorem integrable_coordLaw (S : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (coordLaw S) := by
  have hd : Integrable f (ENNReal.ofReal S • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hr : Integrable f (ENNReal.ofReal (1 - S) • volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    Integrable.smul_measure (hf.continuousOn.integrableOn_compact isCompact_Icc)
      ENNReal.ofReal_ne_top
  exact hd.add_measure hr

/-- `𝔼 (c − f)² = c² − 2c 𝔼f + 𝔼f²` under a probability measure. -/
theorem integral_sq_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (c : ℝ) :
    ∫ y, (c - f y) ^ 2 ∂μ = c ^ 2 - 2 * c * ∫ y, f y ∂μ + ∫ y, f y ^ 2 ∂μ := by
  have e : (fun y => (c - f y) ^ 2) = fun y => (c ^ 2 - 2 * c * f y) + f y ^ 2 := by
    funext y; ring
  have i1 : Integrable (fun y => c ^ 2 - 2 * c * f y) μ :=
    (integrable_const (c ^ 2)).sub (hf.const_mul (2 * c))
  have s1 : ∫ y, (c ^ 2 - 2 * c * f y) + f y ^ 2 ∂μ
      = ∫ y, (c ^ 2 - 2 * c * f y) ∂μ + ∫ y, f y ^ 2 ∂μ := integral_add i1 hf2
  have s2 : ∫ y, (c ^ 2 - 2 * c * f y) ∂μ = ∫ _y, c ^ 2 ∂μ - ∫ y, 2 * c * f y ∂μ :=
    integral_sub (integrable_const (c ^ 2)) (hf.const_mul (2 * c))
  rw [e, s1, s2, integral_const, integral_const_mul]
  simp

/-- `𝔼 (f² − 2 f A + B) = 𝔼f² − 2 (𝔼f) A + B` under a probability measure. -/
theorem integral_sq_expand {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (A B : ℝ) :
    ∫ x, (f x ^ 2 - 2 * f x * A + B) ∂μ
      = ∫ x, f x ^ 2 ∂μ - 2 * (∫ x, f x ∂μ) * A + B := by
  have i2 : Integrable (fun x => 2 * f x * A) μ := (hf.const_mul 2).mul_const A
  have i1 : Integrable (fun x => f x ^ 2 - 2 * f x * A) μ := hf2.sub i2
  have s1 : ∫ x, (f x ^ 2 - 2 * f x * A) + B ∂μ
      = ∫ x, (f x ^ 2 - 2 * f x * A) ∂μ + ∫ _x, B ∂μ := integral_add i1 (integrable_const B)
  have s2 : ∫ x, (f x ^ 2 - 2 * f x * A) ∂μ = ∫ x, f x ^ 2 ∂μ - ∫ x, 2 * f x * A ∂μ :=
    integral_sub hf2 i2
  rw [s1, s2, integral_mul_const, integral_const_mul, integral_const]
  simp

/-- Issue #37's device, `Var(h(X)) = ½ 𝔼 (h(X) − h(X'))²` for an independent
copy `X'`, used as a comparison: if the increments of `u` are pointwise no
larger in square than those of `w`, then `Var(u(X)) ≤ Var(w(X))`. The variance
is written `𝔼h² − (𝔼h)²`. -/
theorem variance_le_of_increment_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {u w : ℝ → ℝ}
    (hu : Integrable u μ) (hu2 : Integrable (fun x => u x ^ 2) μ)
    (hw : Integrable w μ) (hw2 : Integrable (fun x => w x ^ 2) μ)
    (h : ∀ x y, (u x - u y) ^ 2 ≤ (w x - w y) ^ 2) :
    ∫ x, u x ^ 2 ∂μ - (∫ x, u x ∂μ) ^ 2 ≤ ∫ x, w x ^ 2 ∂μ - (∫ x, w x ∂μ) ^ 2 := by
  have int_sq : ∀ {f : ℝ → ℝ}, Integrable f μ → Integrable (fun x => f x ^ 2) μ → ∀ c : ℝ,
      Integrable (fun y => (c - f y) ^ 2) μ := by
    intro f hf hf2 c
    have e : (fun y => (c - f y) ^ 2) = fun y => (c ^ 2 - 2 * c * f y) + f y ^ 2 := by
      funext y; ring
    rw [e]; exact ((integrable_const _).sub (hf.const_mul _)).add hf2
  have inner : ∀ x, u x ^ 2 - 2 * u x * ∫ y, u y ∂μ + ∫ y, u y ^ 2 ∂μ
      ≤ w x ^ 2 - 2 * w x * ∫ y, w y ∂μ + ∫ y, w y ^ 2 ∂μ := by
    intro x
    rw [← integral_sq_sub hu hu2, ← integral_sq_sub hw hw2]
    exact integral_mono (int_sq hu hu2 _) (int_sq hw hw2 _) (fun y => h x y)
  have outer := integral_mono
    ((hu2.sub ((hu.const_mul 2).mul_const (∫ y, u y ∂μ))).add
      (integrable_const (∫ y, u y ^ 2 ∂μ)))
    ((hw2.sub ((hw.const_mul 2).mul_const (∫ y, w y ∂μ))).add
      (integrable_const (∫ y, w y ^ 2 ∂μ))) inner
  simp only [Pi.add_apply, Pi.sub_apply] at outer
  rw [integral_sq_expand hu hu2, integral_sq_expand hw hw2] at outer
  nlinarith [outer]

/-- Issue #37, Section 1, the one-coordinate bound: for `0 ≤ a ≤ 1` and any
`z`, `𝔼 (X − (aX + z)₊)² ≥ (1 − a)² v`, with `X` drawn from the coordinate law
and `v = coordVar S`. "A second moment is at least the corresponding variance",
and the variance is compared with that of `(1 − a) X`. -/
theorem row_lower_bound {S a z : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 - a) ^ 2 * coordVar S ≤ ∫ x, (x - max (a * x + z) 0) ^ 2 ∂(coordLaw S) := by
  have : IsProbabilityMeasure (coordLaw S) := ⟨coordLaw_univ h0 h1⟩
  have key := variance_le_of_increment_sq (μ := coordLaw S)
    (u := fun x => (1 - a) * x) (w := fun x => x - max (a * x + z) 0)
    (integrable_coordLaw S (by fun_prop)) (integrable_coordLaw S (by fun_prop))
    (integrable_coordLaw S (by fun_prop)) (integrable_coordLaw S (by fun_prop))
    (fun x y => by
      have := residual_increment_sq (z := z) ha0 ha1 x y
      calc ((1 - a) * x - (1 - a) * y) ^ 2 = (1 - a) ^ 2 * (x - y) ^ 2 := by ring
        _ ≤ _ := this)
  have e1 : ∫ x, ((1 - a) * x) ^ 2 ∂(coordLaw S) = (1 - a) ^ 2 * ((1 - S) / 3) := by
    have e : (fun x : ℝ => ((1 - a) * x) ^ 2) = fun x => (1 - a) ^ 2 * x ^ 2 := by
      funext x; ring
    rw [e, integral_const_mul, integral_coordLaw h0 h1 (f := fun x => x ^ 2) (by fun_prop),
      integral_pow]
    ring
  have e2 : ∫ x, (1 - a) * x ∂(coordLaw S) = (1 - a) * ((1 - S) / 2) := by
    rw [integral_const_mul, coordLaw_mean h0 h1]
  rw [e1, e2] at key
  have hv : (1 - a) ^ 2 * coordVar S
      = (1 - a) ^ 2 * ((1 - S) / 3) - ((1 - a) * ((1 - S) / 2)) ^ 2 := by
    rw [coordVar]; ring
  nlinarith [key, sq_nonneg (∫ x, (x - max (a * x + z) 0) ∂(coordLaw S))]


/-! ## One output at a time -/

/-- The diagonal of the Gram matrix, the squared length of column `i`, is nonnegative. -/
theorem gram_diag_nonneg {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    0 ≤ (Wᵀ * W) i i := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => by simpa [Matrix.transpose_apply] using mul_self_nonneg (W k i)

/-- Output `i`'s term of the task loss is at least `(1 − aᵢ)₊² v`. -/
theorem output_lower_bound {n k : ℕ} {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (p : Params n (k + 1)) (i : Fin (k + 1)) :
    (max (1 - (p.1ᵀ * p.1) i i) 0) ^ 2 * coordVar S ≤
      ∫ x, (x i - network p x i) ^ 2 ∂(dataLaw (k + 1) S) := by
  have : Fact (0 ≤ S) := ⟨h0⟩
  have : Fact (S ≤ 1) := ⟨h1⟩
  set G := p.1ᵀ * p.1 with hG
  set a := G i i
  have ha0 : 0 ≤ a := gram_diag_nonneg p.1 i
  have hv : 0 ≤ coordVar S := by
    unfold coordVar; have : 0 ≤ (1 - S) * (1 + 3 * S) := by nlinarith
    linarith
  set f : (Fin (k + 1) → ℝ) → ℝ := fun x => (x i - network p x i) ^ 2 with hf
  have hfc : Continuous f := by
    simp only [hf, network]; fun_prop
  rcases le_total a 1 with ha1 | ha1
  · -- Split off coordinate `i`.
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => coordLaw S) i
    have hint : Integrable f (dataLaw (k + 1) S) := integrable_dataLaw h0 h1 hfc
    set g : ℝ × (Fin k → ℝ) → ℝ := fun q => f ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) => ℝ) i).symm q) with hg
    have hcomp : g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i) = f := by
      funext x; simp only [hg, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    have hgint : Integrable g ((coordLaw S).prod (Measure.pi fun _ : Fin k => coordLaw S)) := by
      have := e.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).measurableEmbedding (g := g)
      rw [hcomp] at this
      exact this.1 hint
    have htrans : ∫ x, f x ∂(dataLaw (k + 1) S)
        = ∫ q, g q ∂((coordLaw S).prod (Measure.pi fun _ : Fin k => coordLaw S)) := by
      rw [← e.integral_comp' g]
      exact congrArg (fun F => ∫ x, F x ∂(dataLaw (k + 1) S)) hcomp.symm
    rw [htrans, integral_prod_symm g hgint]
    -- The inner integral, for fixed values `y` of the other coordinates.
    have inner : ∀ y : Fin k → ℝ, (max (1 - a) 0) ^ 2 * coordVar S ≤ ∫ t, g (t, y) ∂(coordLaw S) := by
      intro y
      set z := ∑ j, G i (i.succAbove j) * y j + p.2 i
      have hgt : ∀ t, g (t, y) = (t - max (a * t + z) 0) ^ 2 := by
        intro t
        simp only [hg, hf, network, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Pi.add_apply, Matrix.mulVec,
          dotProduct]
        rw [Fin.sum_univ_succAbove _ i]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ← hG]
        congr 2
        simp only [z, a]; ring_nf
      simp_rw [hgt]
      rw [max_eq_left (by linarith)]
      exact row_lower_bound h0 h1 ha0 ha1
    calc (max (1 - a) 0) ^ 2 * coordVar S
        = ∫ _y, (max (1 - a) 0) ^ 2 * coordVar S ∂(Measure.pi fun _ : Fin k => coordLaw S) := by
          simp
      _ ≤ _ := by
          refine integral_mono (integrable_const _) hgint.integral_prod_right inner
  · -- A long column: the bound is `0`.
    rw [max_eq_right (by linarith)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact integral_nonneg fun x => sq_nonneg _

/-! ## The lifted bound -/

/-- Issue #37, Section 1: `L(W, b) ≥ v · ∑ᵢ (1 − aᵢ)₊²`, with `aᵢ = (WᵀW)ᵢᵢ`,
for `0 ≤ S ≤ 1`. -/
theorem taskLoss_lower_bound {n m : ℕ} {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (p : Params n m) :
    coordVar S * ∑ i, (max (1 - (p.1ᵀ * p.1) i i) 0) ^ 2 ≤ taskLoss S p := by
  cases m with
  | zero => simp [taskLoss]
  | succ k =>
    unfold taskLoss
    rw [integral_finset_sum _ (fun i _ => integrable_dataLaw h0 h1 (by simp only [network]; fun_prop)),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm]; exact output_lower_bound h0 h1 p i


theorem coordVar_nonneg {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) : 0 ≤ coordVar S := by
  unfold coordVar
  have : 0 ≤ 1 - S := by linarith
  have : 0 ≤ 1 + 3 * S := by linarith
  positivity


end IntegralAscent.MAIS.O47

open Matrix Module

namespace IntegralAscent.MAIS.O47

/-- The squared Frobenius norm of a square matrix is `∑ₖ ‖A uₖ‖²` over any
orthonormal basis `u` of Euclidean space. -/
theorem sum_norm_sq_toEuclideanLin {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) (Fin m) ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin m))) :
    ∑ k, ‖Matrix.toEuclideanLin A (b k)‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  classical
  set L := Matrix.toEuclideanLin A
  have h1 : ∀ x, ‖L x‖ ^ 2 = inner ℝ x ((LinearMap.adjoint L ∘ₗ L) x) := by
    intro x
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  simp_rw [h1]
  rw [← LinearMap.trace_eq_sum_inner,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin m) ℝ)]
  simp_rw [← h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [L, Matrix.toEuclideanLin_apply, Matrix.mulVec_single]

/-- The matrix step: `m − n ≤ ‖I − WᵀW‖_F²` for every `n × m` matrix `W`. -/
theorem le_frobenius_one_sub_gram {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    (m : ℝ) - n ≤ ∑ i, ∑ j, ((1 - Wᵀ * W : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2 := by
  classical
  set A : Matrix (Fin m) (Fin m) ℝ := 1 - Wᵀ * W
  set L := Matrix.toEuclideanLin A
  set K := LinearMap.ker (Matrix.toEuclideanLin W)
  -- `I − WᵀW` fixes the kernel of `W`.
  have hfix : ∀ x ∈ K, L x = x := by
    intro x hx
    have hW : W *ᵥ (WithLp.ofLp x) = 0 := by
      have := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx)
      simpa [Matrix.toEuclideanLin_apply] using this
    ext i
    simp [L, A, Matrix.toEuclideanLin_apply, ← Matrix.mulVec_mulVec, hW]
  -- The kernel has dimension at least `m − n`.
  set d := finrank ℝ K
  have hd : m ≤ n + d := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin W)
    have hr := Submodule.finrank_le (LinearMap.range (Matrix.toEuclideanLin W))
    change _ + d = _ at h
    simp only [finrank_euclideanSpace_fin] at h hr
    omega
  -- An orthonormal basis of the kernel, extended to all of `ℝᵐ`.
  set bK := stdOrthonormalBasis ℝ K
  have hcard : Fintype.card (Fin (finrank ℝ K)) = d := by simp [d]
  let v : Fin (finrank ℝ K) → EuclideanSpace ℝ (Fin m) := fun k => (bK k : EuclideanSpace ℝ (Fin m))
  have hv : Orthonormal ℝ v := bK.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hvinj : Function.Injective v := hv.linearIndependent.injective
  have hvr : Orthonormal ℝ ((↑) : Set.range v → EuclideanSpace ℝ (Fin m)) :=
    (orthonormal_subtype_range hvinj).mpr hv
  obtain ⟨u, b, hvu, hb⟩ := hvr.exists_orthonormalBasis_extension
  have hsum := sum_norm_sq_toEuclideanLin A b
  rw [hb] at hsum
  rw [← hsum, Finset.sum_coe_sort u (fun x => ‖L x‖ ^ 2)]
  have himg : Finset.univ.image v ⊆ u := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact hvu ⟨k, rfl⟩
  calc (m : ℝ) - n ≤ d := by
        have : (m : ℝ) ≤ n + d := by exact_mod_cast hd
        linarith
    _ = ∑ k, ‖L (v k)‖ ^ 2 := by
        rw [Finset.sum_congr rfl fun k _ => by rw [hfix (v k) (bK k).2, hv.1 k]]
        simp [hcard]
    _ = ∑ x ∈ Finset.univ.image v, ‖L x‖ ^ 2 := by
        rw [Finset.sum_image fun a _ b _ h => hvinj h]
    _ ≤ ∑ x ∈ u, ‖L x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity

/-- An entry of the Gram matrix is the dot product of two columns. -/
theorem gram_apply {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    (Wᵀ * W) i j = W.col i ⬝ᵥ W.col j := by
  simp [Matrix.mul_apply, dotProduct]

/-- The shortening factor of issue #37: `1` for a column of squared length at
most `1`, and `1/‖Wᵢ‖` for a longer one. -/
noncomputable def shorten (a : ℝ) : ℝ := if a ≤ 1 then 1 else 1 / Real.sqrt a

/-- The matrix step in the form issue #37 uses it, with shortened columns:
`m − n ≤ ∑ᵢ (1 − aᵢ)₊² + ∑_{i≠j} ⟨Wᵢ, Wⱼ⟩²`, where `aᵢ = (WᵀW)ᵢᵢ`.

Columns longer than `1` are scaled to length `1`. That makes their diagonal
term `0`, which is what `(1 − aᵢ)₊` gives them, and shrinks every
off-diagonal term. The scaled matrix is still `n × m`, so the matrix step
applies to it. -/
theorem le_posPart_sq_add_interference {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    (m : ℝ) - n ≤ ∑ i, (max (1 - (Wᵀ * W) i i) 0) ^ 2 +
      ∑ i, ∑ j, if i = j then 0 else (W.col i ⬝ᵥ W.col j) ^ 2 := by
  classical
  set d : Fin m → ℝ := fun i => shorten ((Wᵀ * W) i i)
  have hGii : ∀ i, 0 ≤ (Wᵀ * W) i i := fun i => by
    rw [gram_apply]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    simp only [d, shorten]; split_ifs <;> positivity
  have hd1 : ∀ i, d i ≤ 1 := fun i => by
    simp only [d, shorten]
    split_ifs with h
    · exact le_rfl
    · replace h := not_le.mp h
      rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
      exact ((Real.lt_sqrt zero_le_one).mpr (by nlinarith)).le

  have hV : ∀ i j, ((W * Matrix.diagonal d)ᵀ * (W * Matrix.diagonal d)) i j = d i * (Wᵀ * W) i j * d j := by
    intro i j
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [show Matrix.diagonal d * Wᵀ * (W * Matrix.diagonal d)
        = Matrix.diagonal d * (Wᵀ * W) * Matrix.diagonal d by
      simp only [Matrix.mul_assoc]]
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hentry : ∀ i j, ((1 - (W * Matrix.diagonal d)ᵀ * (W * Matrix.diagonal d) : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2 ≤
      (if i = j then (max (1 - (Wᵀ * W) i i) 0) ^ 2 else 0) +
        (if i = j then 0 else (W.col i ⬝ᵥ W.col j) ^ 2) := by
    intro i j
    rw [Matrix.sub_apply, hV]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, if_true, add_zero]
      by_cases ha : (Wᵀ * W) i i ≤ 1
      · have : d i = 1 := by simp [d, shorten, ha]
        rw [this, max_eq_left (by linarith)]
        ring_nf; exact le_rfl
      · replace ha := not_le.mp ha
        have hs : Real.sqrt ((Wᵀ * W) i i) ^ 2 = (Wᵀ * W) i i := Real.sq_sqrt (hGii i)
        have hsp : 0 < Real.sqrt ((Wᵀ * W) i i) := Real.sqrt_pos.mpr (by linarith)
        have : d i * (Wᵀ * W) i i * d i = 1 := by
          simp only [d, shorten, if_neg (not_le.mpr ha)]
          field_simp
          linarith [hs]
        rw [this]; simp
    · simp only [Matrix.one_apply_ne hij, if_neg hij, zero_add, zero_sub, neg_sq]
      rw [← gram_apply]
      have h1 : (d i * d j) ^ 2 ≤ 1 := by
        have := mul_le_one₀ (hd1 i) (hd0 j) (hd1 j)
        nlinarith [mul_nonneg (hd0 i) (hd0 j)]
      nlinarith [sq_nonneg ((Wᵀ * W) i j)]
  calc (m : ℝ) - n ≤ ∑ i, ∑ j, ((1 - (W * Matrix.diagonal d)ᵀ * (W * Matrix.diagonal d) : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2 :=
        le_frobenius_one_sub_gram (W * Matrix.diagonal d)
    _ ≤ ∑ i, ∑ j, ((if i = j then (max (1 - (Wᵀ * W) i i) 0) ^ 2 else 0) +
          (if i = j then 0 else (W.col i ⬝ᵥ W.col j) ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end IntegralAscent.MAIS.O47


namespace IntegralAscent.MAIS.O47

open MeasureTheory Matrix

/-! ## The representative -/

/-- Columns `0, …, n−1` are the standard basis of `ℝⁿ`; the rest are `0`. -/
noncomputable def storeW (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => if (i : ℕ) = j then 1 else 0

/-- Bias `0` on stored coordinates, `(1 − S)/2`, the mean, on dropped ones. -/
noncomputable def storeB (n m : ℕ) (S : ℝ) : Fin m → ℝ :=
  fun j => if (j : ℕ) < n then 0 else (1 - S) / 2

/-- Issue #37's representative. -/
noncomputable def storeRep (n m : ℕ) (S : ℝ) : Params n m := (storeW n m, storeB n m S)

theorem gram_storeW (n m : ℕ) (j k : Fin m) :
    ((storeW n m)ᵀ * storeW n m) j k = if j = k ∧ (j : ℕ) < n then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, storeW]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (if i = (j : ℕ) then (1 : ℝ) else 0) * (if i = (k : ℕ) then 1 else 0)) n]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range n) (j : ℕ)]
  by_cases hjk : j = k
  · subst hjk; simp [Finset.mem_range]
  · have : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    simp [hjk, this]

/-- The representative's penalty is `0`: distinct columns are orthogonal. -/
theorem interference_storeW (n m : ℕ) : interference (storeW n m) = 0 := by
  rw [interference_eq_gram]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, gram_storeW]

theorem gram_storeW_mulVec (n m : ℕ) (x : Fin m → ℝ) (j : Fin m) :
    (((storeW n m)ᵀ * storeW n m) *ᵥ x) j = if (j : ℕ) < n then x j else 0 := by
  simp only [mulVec, dotProduct, gram_storeW]
  by_cases hj : (j : ℕ) < n
  · simp [hj, ite_mul, Finset.sum_ite_eq]
  · simp [hj]

/-- On the cube, the representative's output is `xⱼ` on stored coordinates and
the mean on dropped ones. -/
theorem network_storeRep {n m : ℕ} {S : ℝ} (h1 : S ≤ 1) {x : Fin m → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) :
    network (storeRep n m S) x j = if (j : ℕ) < n then x j else (1 - S) / 2 := by
  simp only [network, storeRep, Pi.add_apply, gram_storeW_mulVec, storeB]
  by_cases hj : (j : ℕ) < n
  · simp [hj, (hx j).1]
  · have : 0 ≤ (1 - S) / 2 := by linarith
    simp [hj, this]

/-- The marginal of one coordinate of the data law is the coordinate law. -/
theorem integral_dataLaw_eval {m : ℕ} {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g) (j : Fin m) :
    ∫ x, g (x j) ∂(dataLaw m S) = ∫ y, g y ∂(coordLaw S) := by
  have : Fact (0 ≤ S) := ⟨h0⟩
  have : Fact (S ≤ 1) := ⟨h1⟩
  have hmp : MeasurePreserving (Function.eval j) (dataLaw m S) (coordLaw S) :=
    measurePreserving_eval (fun _ => coordLaw S) j
  rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable
    hg.aestronglyMeasurable]

theorem sum_dropped (n m : ℕ) (hnm : n ≤ m) (c : ℝ) :
    ∑ j : Fin m, (if (j : ℕ) < n then (0 : ℝ) else c) = ((m : ℝ) - n) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then (0 : ℝ) else c) m,
    Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.range m).filter (fun i => ¬ i < n) = Finset.Ico n m := by
    ext i; simp [Finset.mem_Ico, and_comm]
  rw [this, Nat.card_Ico, Nat.cast_sub hnm]

/-- The representative's task loss is `(m − n) v`. -/
theorem taskLoss_storeRep {n m : ℕ} {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (hnm : n ≤ m) :
    taskLoss S (storeRep n m S) = ((m : ℝ) - n) * coordVar S := by
  have hae : (fun x => ∑ j, (x j - network (storeRep n m S) x j) ^ 2) =ᵐ[dataLaw m S]
      fun x => ∑ j : Fin m, (if (j : ℕ) < n then 0 else (x j - (1 - S) / 2) ^ 2) := by
    filter_upwards [dataLaw_ae_cube m S] with x hx
    have hx' : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => Set.mem_univ_pi.1 hx j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [network_storeRep h1 hx' j]
    by_cases hj : (j : ℕ) < n <;> simp [hj]
  unfold taskLoss
  rw [integral_congr_ae hae, integral_finset_sum _ (fun j _ => integrable_dataLaw h0 h1
    (by by_cases h : (j : ℕ) < n <;> simp only [h, if_true, if_false] <;> fun_prop))]
  have hj : ∀ j : Fin m, ∫ x, (if (j : ℕ) < n then (0 : ℝ) else (x j - (1 - S) / 2) ^ 2)
      ∂(dataLaw m S) = if (j : ℕ) < n then 0 else coordVar S := by
    intro j
    by_cases h : (j : ℕ) < n
    · simp [h]
    · simp only [h, if_false]
      rw [integral_dataLaw_eval h0 h1 (g := fun y => (y - (1 - S) / 2) ^ 2) (by fun_prop) j,
        coordLaw_variance h0 h1]
  simp only [hj]
  exact sum_dropped n m hnm _

theorem objective_storeRep {n m : ℕ} {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (hnm : n ≤ m)
    (lam : ℝ) : objective S lam (storeRep n m S) = ((m : ℝ) - n) * coordVar S := by
  simp only [objective, storeRep, interference_storeW, mul_zero, add_zero]
  exact taskLoss_storeRep h0 h1 hnm

/-! ## The lower bound for every `λ ≥ v` -/

theorem interference_nonneg {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ interference W :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact le_rfl
    · positivity

/-- `L + λR ≥ (m − n) v` for every `λ ≥ v`. No `n ≥ 1` is needed. -/
theorem objective_lower_bound {n m : ℕ} {S lam : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (hlam : coordVar S ≤ lam) (p : Params n m) :
    ((m : ℝ) - n) * coordVar S ≤ objective S lam p := by
  have hv := coordVar_nonneg h0 h1
  have hL := taskLoss_lower_bound h0 h1 p
  have hM := le_posPart_sq_add_interference p.1
  have hR := interference_nonneg p.1
  unfold objective
  unfold interference at hR ⊢
  nlinarith [mul_le_mul_of_nonneg_right hM hv, mul_le_mul_of_nonneg_right hlam hR]

/-- For `λ ≥ v` and `n ≤ m`, the representative is a minimiser. -/
theorem storeRep_mem_argmin {n m : ℕ} {S lam : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (hnm : n ≤ m)
    (hlam : coordVar S ≤ lam) : storeRep n m S ∈ argminSet (n := n) (m := m) S lam :=
  fun q => (objective_storeRep h0 h1 hnm lam).symm ▸ objective_lower_bound h0 h1 hlam q

/-- The second half of `Issue37StrongRegularisation`, with its hypotheses: every
minimiser has objective `(m − n) v`. -/
theorem issue37_minimum_value :
    ∀ (n m : ℕ) (S lam : ℝ), 1 ≤ n → n < m → 0 ≤ S → S < 1 → coordVar S < lam →
      ∀ p ∈ argminSet (n := n) (m := m) S lam,
        objective S lam p = ((m : ℝ) - n) * coordVar S := by
  intro n m S lam _ hnm h0 h1 hlam p hp
  refine le_antisymm ?_ (objective_lower_bound h0 h1.le hlam.le p)
  have := hp (storeRep n m S)
  rwa [objective_storeRep h0 h1.le hnm.le] at this

/-- The argmin is not empty for `λ ≥ v`. -/
theorem argmin_nonempty {n m : ℕ} {S lam : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (hnm : n ≤ m)
    (hlam : coordVar S ≤ lam) : (argminSet (n := n) (m := m) S lam).Nonempty :=
  ⟨_, storeRep_mem_argmin h0 h1 hnm hlam⟩

#print axioms taskLoss_storeRep
#print axioms issue37_minimum_value
#print axioms argmin_nonempty

end IntegralAscent.MAIS.O47

namespace IntegralAscent.MAIS.O47
open Matrix
theorem gram_eq_zero_of_interference_eq_zero {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ}
    (h : interference W = 0) {i j : Fin m} (hij : i ≠ j) : (Wᵀ * W) i j = 0 := by
  rw [interference_eq_gram] at h
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ ∑ j, (if i = j then (0 : ℝ) else ((Wᵀ * W) i j) ^ 2) :=
    fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => by split_ifs <;> positivity)).mp hi j (Finset.mem_univ _)
  rw [if_neg hij] at hj
  exact (pow_eq_zero_iff two_ne_zero).mp hj


theorem interference_eq_zero_of_mem_argmin {n m : ℕ} {S lam : ℝ} (h0 : 0 ≤ S) (h1 : S < 1)
    (hnm : n ≤ m) (hlam : coordVar S < lam) {p : Params n m}
    (hp : p ∈ argminSet (n := n) (m := m) S lam) :
    interference p.1 = 0 ∧ taskLoss S p = ((m : ℝ) - n) * coordVar S := by
  have hval : objective S lam p = ((m : ℝ) - n) * coordVar S := by
    refine le_antisymm ?_ (objective_lower_bound h0 h1.le hlam.le p)
    have := hp (storeRep n m S)
    rwa [objective_storeRep h0 h1.le hnm] at this
  have hlow := objective_lower_bound h0 h1.le (le_refl (coordVar S)) p
  have hR0 := interference_nonneg p.1
  unfold objective at hval hlow
  have hR : interference p.1 = 0 := by
    by_contra hne
    have hpos : 0 < interference p.1 := lt_of_le_of_ne hR0 (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.mpr hlam) hpos]
  refine ⟨hR, ?_⟩
  rw [hR, mul_zero, add_zero] at hval
  exact hval


end IntegralAscent.MAIS.O47

namespace O44
open Matrix IntegralAscent.MAIS.O47

/-- Maximum absolute cosine, zero when no eligible pair exists. -/
noncomputable def coherence {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sSup (insert 0 {t : ℝ | ∃ i j : Fin m, i ≠ j ∧ W.col i ≠ 0 ∧ W.col j ≠ 0 ∧
    t = |W.col i ⬝ᵥ W.col j| /
      (Real.sqrt (W.col i ⬝ᵥ W.col i) * Real.sqrt (W.col j ⬝ᵥ W.col j))})

/-- Strictly above v all original optimizers exist (the set is nonempty)
and have zero coherence. Nothing is claimed at the equality endpoint. -/
theorem strict_tail {n m : ℕ} {S t : ℝ} (hS : 0 ≤ S) (hS' : S < 1)
    (hsize : n ≤ m) (ht : coordVar S < t) :
    (argminSet (n := n) (m := m) S t).Nonempty ∧
      ∀ p ∈ argminSet (n := n) (m := m) S t, coherence p.1 = 0 := by
  refine ⟨argmin_nonempty hS hS'.le hsize ht.le, ?_⟩
  intro p hp
  have hz := (interference_eq_zero_of_mem_argmin hS hS' hsize ht hp).1
  refine IsGreatest.csSup_eq ⟨Set.mem_insert _ _, ?_⟩
  rintro y (rfl | ⟨i,j,hij,_,_,rfl⟩)
  · exact le_rfl
  · rw [← gram_apply, gram_eq_zero_of_interference_eq_zero hz hij, abs_zero, zero_div]

end O44

#print axioms O44.strict_tail
