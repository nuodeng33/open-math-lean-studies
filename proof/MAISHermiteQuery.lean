module

public import MAISRealSignature
public import MAISPolynomialSigns
public import MAISSymmetricElimination
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Radical
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Hermite's trace formula for Tarski queries

A square-free real polynomial quotient decomposes into irreducible
factors. A factor with a real root contributes its sign, and a factor
with no real root is isomorphic to the complex numbers and contributes
zero. Chinese remaindering and additivity of signature assemble the
formula for the original quotient.
-/

open Polynomial SignType QuadraticMap UniqueFactorizationMonoid
open MAIS.RealSignature MAIS.PolynomialSigns MAIS.SymmetricElimination
open scoped Polynomial

namespace MAIS.HermiteQuery

noncomputable section

private def crtRing (p q : ℝ[X]) (hpq : IsCoprime p q) :
    AdjoinRoot (p * q) ≃+* AdjoinRoot p × AdjoinRoot q := by
  let I : Ideal ℝ[X] := Ideal.span {p}
  let J : Ideal ℝ[X] := Ideal.span {q}
  have hIJ : IsCoprime I J := (Ideal.isCoprime_span_singleton_iff p q).mpr hpq
  exact (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton p q).symm).trans
    (Ideal.quotientMulEquivQuotientProd I J hIJ)

private theorem crtRing_mk (p q : ℝ[X]) (h : IsCoprime p q) (g : ℝ[X]) :
    crtRing p q h (AdjoinRoot.mk (p * q) g) = (AdjoinRoot.mk p g, AdjoinRoot.mk q g) := by
  let I : Ideal ℝ[X] := Ideal.span {p}
  let J : Ideal ℝ[X] := Ideal.span {q}
  have hIJ : IsCoprime I J := (Ideal.isCoprime_span_singleton_iff p q).mpr h
  have he : Ideal.span ({p * q} : Set ℝ[X]) = I * J :=
    (Ideal.span_singleton_mul_span_singleton p q).symm
  change Ideal.quotientMulEquivQuotientProd I J hIJ
      (Ideal.quotEquivOfEq he (Ideal.Quotient.mk (Ideal.span ({p * q} : Set ℝ[X])) g)) =
    (Ideal.Quotient.mk I g, Ideal.Quotient.mk J g)
  rw [Ideal.quotEquivOfEq_mk]
  apply Prod.ext
  · rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.Quotient.factor_mk]
  · rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.Quotient.factor_mk]

private def crt (p q : ℝ[X]) (h : IsCoprime p q) :
    AdjoinRoot (p * q) ≃ₐ[ℝ] AdjoinRoot p × AdjoinRoot q :=
  AlgEquiv.ofCommutes (e := crtRing p q h) (fun c => crtRing_mk p q h (C c))

private theorem crt_mk (p q : ℝ[X]) (h : IsCoprime p q) (g : ℝ[X]) :
    crt p q h (AdjoinRoot.mk (p * q) g) = (AdjoinRoot.mk p g, AdjoinRoot.mk q g) :=
  crtRing_mk p q h g

private theorem irreducible_real_roots {p : ℝ[X]} (hp : Irreducible p) {r : ℝ}
    (hr : p.IsRoot r) : p.roots.toFinset = {r} := by
  classical
  have hdiv : X - C r ∣ p := dvd_iff_isRoot.mpr hr
  have hdiv' : p ∣ X - C r := ((irreducible_X_sub_C r).associated_of_dvd hp hdiv).dvd'
  ext x
  rw [Multiset.mem_toFinset, mem_roots hp.ne_zero, Finset.mem_singleton]
  refine ⟨fun hx => ?_, fun hx => hx.symm ▸ hr⟩
  obtain ⟨q, he⟩ := hdiv'
  have hz : (X - C r).IsRoot x := by rw [he, IsRoot.def, eval_mul, hx, zero_mul]
  simpa [IsRoot.def, sub_eq_zero] using hz

private def legacyLift {S : Type*} [CommRing S] [Algebra ℝ S] (p : ℝ[X]) (z : S)
    (h : aeval z p = 0) : AdjoinRoot p →ₐ[ℝ] S :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℝ S) z (by simpa [aeval_def] using h)

private theorem legacyLift_mk {S : Type*} [CommRing S] [Algebra ℝ S] (p : ℝ[X]) (z : S)
    (h : aeval z p = 0) (g : ℝ[X]) : legacyLift p z h (AdjoinRoot.mk p g) = aeval z g := by
  rfl

private def evalRealEquiv {p : ℝ[X]} (hp : Irreducible p) {r : ℝ}
    (hr : p.IsRoot r) : AdjoinRoot p ≃ₐ[ℝ] ℝ := by
  letI : Fact (Irreducible p) := ⟨hp⟩
  let f := legacyLift p r (show aeval r p = 0 by simpa using hr)
  exact AlgEquiv.ofBijective f ⟨f.injective, fun y =>
    ⟨algebraMap ℝ (AdjoinRoot p) y, by rw [AlgHom.commutes, Algebra.algebraMap_self_apply]⟩⟩

private def evalComplexEquiv {p : ℝ[X]} (hp : Irreducible p) {z : ℂ}
    (hz : aeval z p = 0) (him : z.im ≠ 0) : AdjoinRoot p ≃ₐ[ℝ] ℂ := by
  letI : Fact (Irreducible p) := ⟨hp⟩
  let f := legacyLift p z hz
  refine AlgEquiv.ofBijective f ⟨f.injective, fun y => ?_⟩
  let b := y.im / z.im
  let a := y.re - b * z.re
  refine ⟨AdjoinRoot.mk p (C a + C b * X), ?_⟩
  change legacyLift p z hz _ = y
  rw [legacyLift_mk]
  simp only [map_add, map_mul, aeval_C, aeval_X]
  change (a : ℂ) + (b : ℂ) * z = y
  apply Complex.ext
  · simp [Complex.mul_re, a]
  · simp [Complex.mul_im, b, him]

private theorem weightedTrace_irreducible {p : ℝ[X]} (hp : Irreducible p) (g : ℝ[X]) :
    HasSignature (weightedTrace (AdjoinRoot.mk p g))
      (∑ r ∈ p.roots.toFinset, (sign (g.eval r) : ℤ)) := by
  classical
  by_cases hr : ∃ r : ℝ, p.IsRoot r
  · obtain ⟨r, hr⟩ := hr
    rw [irreducible_real_roots hp hr, Finset.sum_singleton]
    let e := evalRealEquiv hp hr
    have he : e (AdjoinRoot.mk p g) = g.eval r := by
      have hh : aeval r p = 0 := by simpa using hr
      change legacyLift p r hh (AdjoinRoot.mk p g) = _
      rw [legacyLift_mk, coe_aeval_eq_eval]
    apply hasSignature_of_isometry (weightedTrace_isometryOfAlgEquiv e _)
    rw [he]
    exact hasSignature_weightedTrace_real _
  · have he : p.roots.toFinset = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun r hm => hr ⟨r, isRoot_of_mem_roots (Multiset.mem_toFinset.mp hm)⟩
    rw [he, Finset.sum_empty]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (degree_pos_of_irreducible hp).ne'
    have hz' : z.im ≠ 0 := by
      intro him
      have heq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      have hn : p.eval z.re = 0 := by
        rw [heq, show (z.re : ℂ) = algebraMap ℝ ℂ z.re by rfl,
          aeval_algebraMap_apply_eq_algebraMap_eval] at hz
        exact Complex.ofReal_injective hz
      exact hr ⟨z.re, hn⟩
    exact hasSignature_of_isometry (weightedTrace_isometryOfAlgEquiv (evalComplexEquiv hp hz hz') _)
      (hasSignature_weightedTrace_complex _)

private theorem weightedTrace_unit {p : ℝ[X]} (hp : IsUnit p) (g : ℝ[X]) :
    HasSignature (weightedTrace (AdjoinRoot.mk p g))
      (∑ r ∈ p.roots.toFinset, (sign (g.eval r) : ℤ)) := by
  have he : p.roots = 0 := by rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), roots_C]
  rw [he, Multiset.toFinset_zero, Finset.sum_empty]
  have : Subsingleton (AdjoinRoot p) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hp)
  let w : Fin 0 → ℝ := fun _ => 0
  refine ⟨0, w, ⟨{ LinearEquiv.ofSubsingleton (AdjoinRoot p) (Fin 0 → ℝ) with
    map_app' := fun x => by simp [Subsingleton.elim x 0] }⟩, by simp [diagonalSignature]⟩

private theorem sum_roots_mul {p q : ℝ[X]} (h : Squarefree (p * q)) (g : ℝ[X]) :
    (∑ r ∈ (p * q).roots.toFinset, (sign (g.eval r) : ℤ)) =
      (∑ r ∈ p.roots.toFinset, (sign (g.eval r) : ℤ)) +
        (∑ r ∈ q.roots.toFinset, (sign (g.eval r) : ℤ)) := by
  classical
  have hn := h.ne_zero
  have hC := isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul h)
  have hdis : Disjoint p.roots.toFinset q.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro x hp hq
    obtain ⟨a, b, hab⟩ := hC
    have he := congrArg (eval x) hab
    have hp' : p.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hp)
    have hq' : q.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hq)
    simp [hp', hq'] at he
  rw [roots_mul hn, Multiset.toFinset_add, Finset.sum_union hdis]

/-- Hermite's trace form over `ℝ[X]/(p)` has signature equal to the sum
of signs at the distinct real roots of the square-free polynomial. -/
theorem hasSignature_hermite (p : ℝ[X]) (hp : Squarefree p) (g : ℝ[X]) :
    HasSignature (weightedTrace (AdjoinRoot.mk p g))
      (∑ r ∈ p.roots.toFinset, (sign (g.eval r) : ℤ)) := by
  classical
  suffices ∀ n (q : ℝ[X]), q.natDegree = n → Squarefree q →
      HasSignature (weightedTrace (AdjoinRoot.mk q g))
        (∑ r ∈ q.roots.toFinset, (sign (g.eval r) : ℤ)) from
    this p.natDegree p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hn hq
    by_cases hunit : IsUnit q
    · exact weightedTrace_unit hunit g
    obtain ⟨a, ha, b, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hunit hq.ne_zero
    have hbn := hq.of_mul_right.ne_zero
    have hd : 0 < a.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)
    have hbdeg : b.natDegree < n := by
      rw [natDegree_mul ha.ne_zero hbn] at hn
      omega
    have hC := isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul hq)
    let e := crt a b hC
    have h₁ := weightedTrace_irreducible ha g
    have h₂ := ih b.natDegree hbdeg b rfl hq.of_mul_right
    let : Module.Finite ℝ (AdjoinRoot a) := Module.Finite.of_basis
      (AdjoinRoot.powerBasis ha.ne_zero).basis
    let : Module.Finite ℝ (AdjoinRoot b) := Module.Finite.of_basis
      (AdjoinRoot.powerBasis hbn).basis
    rw [sum_roots_mul hq]
    apply hasSignature_of_isometry (weightedTrace_isometryOfAlgEquiv e _)
    rw [show e (AdjoinRoot.mk (a * b) g) = _ from crt_mk a b hC g]
    exact hasSignature_weightedTrace_prod _ h₁ h₂

/-- Trace of multiplication in the power basis, computed from coefficients
of monic polynomial remainders. -/
theorem trace_mk_eq_sum_remainder {p : ℝ[X]} (hp : p.Monic) (g : ℝ[X]) :
    Algebra.trace ℝ (AdjoinRoot p) (AdjoinRoot.mk p g) =
      ∑ k : Fin p.natDegree, ((g * X ^ k.val) %ₘ p).coeff k.val := by
  rw [Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis' hp).basis, Matrix.trace]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, (AdjoinRoot.powerBasis' hp).basis_eq_pow,
    AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  change (AdjoinRoot.powerBasisAux' hp).repr (AdjoinRoot.mk p (g * X ^ k.val)) k = _
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hp _ (show Fin p.natDegree from k)).trans (by rw [AdjoinRoot.modByMonicHom_mk])

/-- The Hermite matrix entry in the power basis is a sum of remainder
coefficients, with no root computation. -/
theorem hermite_entry_eq_sum_remainder {p : ℝ[X]} (hp : p.Monic) (g : ℝ[X])
    (i j : Fin p.natDegree) :
    Algebra.trace ℝ (AdjoinRoot p) (AdjoinRoot.mk p g *
        ((AdjoinRoot.powerBasis' hp).basis i) * ((AdjoinRoot.powerBasis' hp).basis j)) =
      ∑ k : Fin p.natDegree, ((g * X ^ (i.val + j.val + k.val)) %ₘ p).coeff k.val := by
  have hi := (AdjoinRoot.powerBasis' hp).basis_eq_pow (show Fin (AdjoinRoot.powerBasis' hp).dim from i)
  have hj := (AdjoinRoot.powerBasis' hp).basis_eq_pow (show Fin (AdjoinRoot.powerBasis' hp).dim from j)
  rw [hi, hj, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_pow, ← map_mul, ← map_mul, trace_mk_eq_sum_remainder hp]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pow_add, mul_assoc]

/-- The polynomial-remainder matrix is computable from the coefficients
once the monic test polynomial is supplied. -/
def hermiteMatrix {K : Type*} [Field K] (p g : K[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) K :=
  fun i j => ∑ k : Fin p.natDegree, ((g * X ^ (i.val + j.val + k.val)) %ₘ p).coeff k.val

theorem hasSignature_of_matrix_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H T : Matrix ι ι ℝ) (w : ι → ℝ) (ht : IsUnit T.det)
    (hc : T.transpose * H * T = Matrix.diagonal w) :
    HasSignature H.toBilin'.toQuadraticMap (diagonalSignature w) := by
  have he := congruenceIsometry H T ht
  rw [hc] at he
  apply hasSignature_of_isometry he.symm
  have hdiag : (Matrix.diagonal w).toBilin'.toQuadraticMap = weightedSumSquares ℝ w := by
    ext1 x
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply', weightedSumSquares_apply]
    simp only [dotProduct, Matrix.mulVec_diagonal, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hdiag]
  exact hasSignature_weightedSumSquares _

/-- Coordinates of the quotient trace in its power basis. -/
def hermiteMatrix_isometry {p : ℝ[X]} (hp : p.Monic) (g : ℝ[X]) :
    (weightedTrace (AdjoinRoot.mk p g)).IsometryEquiv
      (hermiteMatrix p g).toBilin'.toQuadraticMap := by
  let b := AdjoinRoot.powerBasisAux' hp
  let B := (Algebra.traceForm ℝ (AdjoinRoot p)).comp
    (LinearMap.mulLeft ℝ (AdjoinRoot.mk p g)) LinearMap.id
  have hB : LinearMap.BilinForm.toMatrix b B = hermiteMatrix p g := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    exact hermite_entry_eq_sum_remainder hp g i j
  refine { b.equivFun with map_app' := ?_ }
  intro x
  change (hermiteMatrix p g).toBilin' (b.equivFun x) (b.equivFun x) = B x x
  rw [← hB, Matrix.toBilin'_apply']
  simpa using LinearMap.BilinForm.dotProduct_toMatrix_mulVec b B (b.equivFun x) (b.equivFun x)

/-- A congruence certificate for the remainder matrix certifies the
signature of the quotient trace form. -/
theorem hasSignature_of_hermite_congruence {p : ℝ[X]} (hp : p.Monic) (g : ℝ[X])
    (T : Matrix (Fin p.natDegree) (Fin p.natDegree) ℝ) (w : Fin p.natDegree → ℝ)
    (ht : IsUnit T.det) (hc : T.transpose * hermiteMatrix p g * T = Matrix.diagonal w) :
    HasSignature (weightedTrace (AdjoinRoot.mk p g)) (diagonalSignature w) :=
  hasSignature_of_isometry (hermiteMatrix_isometry hp g)
    (hasSignature_of_matrix_congruence _ T w ht hc)

/-- The two root tests use the product of the cutting polynomial and its
derivative, except when the derivative is identically zero. -/
def rawTestPolynomial {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] (p : ι → K[X]) : K[X] := by
  let P := cuttingPolynomial p
  exact if P.derivative = 0 then P else P * P.derivative

private theorem rawTestPolynomial_ne_zero {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    (p : ι → K[X]) :
    rawTestPolynomial p ≠ 0 := by
  unfold rawTestPolynomial
  dsimp only
  split_ifs with hd
  · exact cuttingPolynomial_ne_zero p
  · exact mul_ne_zero (cuttingPolynomial_ne_zero p) hd

private theorem rawTestPolynomial_roots {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) :
    (rawTestPolynomial p).roots.toFinset = testRoots p := by
  classical
  unfold rawTestPolynomial testRoots
  dsimp only
  split_ifs with hd
  · simp [hd]
  · rw [roots_mul (mul_ne_zero (cuttingPolynomial_ne_zero p) hd), Multiset.toFinset_add]

/-- A monic square-free polynomial containing exactly the distinct roots
of the finite test from `MAISPolynomialSigns`. -/
def testPolynomial {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) : ℝ[X] :=
  normalize (radical (rawTestPolynomial p))

theorem testPolynomial_monic {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) :
    (testPolynomial p).Monic :=
  monic_normalize radical_ne_zero

theorem testPolynomial_squarefree {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) :
    Squarefree (testPolynomial p) := by
  have h : testPolynomial p ∣ radical (rawTestPolynomial p) := normalize_dvd_iff.mpr dvd_rfl
  exact squarefree_radical.squarefree_of_dvd h

theorem testPolynomial_roots {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) :
    (testPolynomial p).roots.toFinset = testRoots p := by
  classical
  rw [← rawTestPolynomial_roots]
  ext r
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
    mem_roots (testPolynomial_monic p).ne_zero, mem_roots (rawTestPolynomial_ne_zero p),
    ← dvd_iff_isRoot, ← dvd_iff_isRoot, testPolynomial, dvd_normalize_iff]
  exact dvd_radical_iff_of_irreducible (irreducible_X_sub_C r) (rawTestPolynomial_ne_zero p)

private theorem common_dvd_divRadical (f : ℝ[X]) :
    ∀ d, d ∣ f → d ∣ f.derivative → d ∣ EuclideanDomain.divRadical f := by
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => simp [EuclideanDomain.divRadical]
  | h1 hu =>
    exact fun d hd _ => (isUnit_of_dvd_unit hd hu).dvd
  | @hpr p n hp =>
    intro d hd hder
    cases n with
    | zero => exact (isUnit_of_dvd_unit hd (by simp)).dvd
    | succ n =>
      have huv : IsCoprime p (C (n + 1 : ℝ) * p.derivative) := by
        apply IsCoprime.mul_right
        · have hunit : IsUnit (C (n + 1 : ℝ)) := (isUnit_iff_ne_zero.mpr (by positivity)).map C
          obtain ⟨u, hu⟩ := hunit
          exact ⟨0, ↑u⁻¹, by simp [← hu]⟩
        · exact hp.irreducible.separable
      obtain ⟨u, v, huv⟩ := huv
      have hd' : d ∣ p ^ n * p := by
        simpa only [Nat.succ_eq_add_one, pow_succ] using hd
      have hder' : d ∣ p ^ n * (C (n + 1 : ℝ) * p.derivative) := by
        rwa [derivative_pow_succ, mul_comm (C (n + 1 : ℝ)) (p ^ n),
          mul_assoc] at hder
      have hpower : d ∣ p ^ n := by
        have hs : d ∣ p ^ n * (u * p + v * (C (n + 1 : ℝ) * p.derivative)) := by
          rw [mul_add, mul_left_comm (p ^ n) u, mul_left_comm (p ^ n) v]
          exact dvd_add (dvd_mul_of_dvd_right hd' u) (dvd_mul_of_dvd_right hder' v)
        simpa only [huv, mul_one] using hs
      obtain ⟨a, ha⟩ := normalize_dvd_iff.mpr (dvd_rfl : p ∣ p)
      have he : EuclideanDomain.divRadical (p ^ n.succ) = a * p ^ n := by
        symm
        apply EuclideanDomain.eq_divRadical
        rw [radical_pow_of_prime hp n.succ_ne_zero, ← mul_assoc, ← ha, pow_succ']
      exact he.symm ▸ dvd_mul_of_dvd_right hpower a
  | @hcp a b hab ha hb =>
    intro d hd hder
    have hC := isRelPrime_iff_isCoprime.mp hab
    obtain ⟨u, v, hua, hvb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hder₁ := (dvd_mul_right u v).trans hder
    have hder₂ := (dvd_mul_left v u).trans hder
    rw [derivative_mul] at hder₁ hder₂
    have h₁ : u ∣ a.derivative := by
      apply (hC.of_isCoprime_of_dvd_left hua).dvd_of_dvd_mul_right
      simpa only [add_sub_cancel_right] using dvd_sub hder₁ (dvd_mul_of_dvd_left hua b.derivative)
    have h₂ : v ∣ b.derivative := by
      apply (hC.of_isCoprime_of_dvd_right hvb).symm.dvd_of_dvd_mul_left
      simpa only [add_sub_cancel_left] using dvd_sub hder₂ (dvd_mul_of_dvd_right hvb a.derivative)
    rw [EuclideanDomain.divRadical_mul hC]
    exact mul_dvd_mul (ha _ hua h₁) (hb _ hvb h₂)

/-- Removing repeated factors can be performed by ordinary Euclidean
polynomial GCD and exact division, followed by making the quotient monic. -/
theorem normalize_div_gcd_derivative_eq_normalize_radical (f : ℝ[X]) (hf : f ≠ 0) :
    normalize (f / EuclideanDomain.gcd f f.derivative) = normalize (radical f) := by
  let d := EuclideanDomain.gcd f f.derivative
  have hd₁ : d ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hd₂ : d ∣ f.derivative := EuclideanDomain.gcd_dvd_right _ _
  have hdn : d ≠ 0 := fun hz => hf (zero_dvd_iff.mp (hz ▸ hd₁))
  have hg : normalize d = normalize (EuclideanDomain.divRadical f) :=
    normalize_eq_normalize (common_dvd_divRadical f d hd₁ hd₂)
      (EuclideanDomain.dvd_gcd (EuclideanDomain.divRadical_dvd_self f) (divRadical_dvd_derivative f))
  have h₁ := congrArg normalize (EuclideanDomain.mul_div_cancel' hdn hd₁)
  have h₂ := congrArg normalize (EuclideanDomain.divRadical_mul_radical (a := f))
  simp only [normalize_mul] at h₁ h₂
  rw [hg] at h₁
  have hn : normalize (EuclideanDomain.divRadical f) ≠ 0 :=
    fun hz => EuclideanDomain.divRadical_ne_zero hf (normalize_eq_zero.mp hz)
  exact mul_left_cancel₀ hn (h₁.trans h₂.symm)

/-- The test polynomial used by the Hermite feasibility rule is given by
the executable Euclidean formula, including the constant case. -/
theorem testPolynomial_eq_euclidean {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) :
    testPolynomial p = normalize (rawTestPolynomial p /
      EuclideanDomain.gcd (rawTestPolynomial p) (rawTestPolynomial p).derivative) :=
  (normalize_div_gcd_derivative_eq_normalize_radical _ (rawTestPolynomial_ne_zero p)).symm

/-- Any certified Hermite signatures give the correct sign-feasibility
answer through the rational count inversion. -/
theorem exists_satisfying_iff_hermite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ[X]) (accepts : (ι → SignType) → Prop) (s : (ι → Fin 3) → ℤ)
    (hs : ∀ powers, HasSignature
      (weightedTrace (AdjoinRoot.mk (testPolynomial p) (∏ i, p i ^ (powers i).val))) (s powers)) :
    (∃ x, accepts (signs p x)) ↔
      accepts (endSigns p false) ∨ accepts (endSigns p true) ∨
        ∃ target, accepts target ∧
          0 < ∑ powers : ι → Fin 3, (∏ i, indicatorCoeff (target i) (powers i)) * (s powers : ℚ) := by
  classical
  rw [exists_satisfying_iff_queries]
  have he (powers : ι → Fin 3) :
      tarskiQuery (testRoots p) (∏ i, p i ^ (powers i).val) = (s powers : ℚ) := by
    have ht := hasSignature_hermite (testPolynomial p) (testPolynomial_squarefree p)
      (∏ i, p i ^ (powers i).val)
    rw [testPolynomial_roots] at ht
    rw [HasSignature.unique (hs powers) ht]
    simp only [tarskiQuery, Int.cast_sum, SignType.intCast_cast]
  simp only [he]

/-- A family of finite matrix certificates can decide a univariate
existential formula without enumerating or approximating any real root. -/
theorem exists_satisfying_iff_hermite_congruences {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ[X]) (accepts : (ι → SignType) → Prop)
    (T : (ι → Fin 3) → Matrix (Fin (testPolynomial p).natDegree)
      (Fin (testPolynomial p).natDegree) ℝ)
    (w : (ι → Fin 3) → Fin (testPolynomial p).natDegree → ℝ)
    (ht : ∀ powers, IsUnit (T powers).det)
    (hc : ∀ powers, (T powers).transpose *
      hermiteMatrix (testPolynomial p) (∏ i, p i ^ (powers i).val) * T powers =
        Matrix.diagonal (w powers)) :
    (∃ x, accepts (signs p x)) ↔
      accepts (endSigns p false) ∨ accepts (endSigns p true) ∨
        ∃ target, accepts target ∧
          0 < ∑ powers : ι → Fin 3, (∏ i, indicatorCoeff (target i) (powers i)) *
            (diagonalSignature (w powers) : ℚ) :=
  exists_satisfying_iff_hermite p accepts (fun powers => diagonalSignature (w powers))
    (fun powers => hasSignature_of_hermite_congruence (testPolynomial_monic p) _ _
      (w powers) (ht powers) (hc powers))

/-- The query evaluation using Euclidean GCD, remainder coefficients and
symmetric elimination. Its input is a list of specialized real polynomials. -/
def hermiteQueryValue {K ι : Type*} [Field K] [LinearOrder K] [Fintype ι]
    (p : ι → K[X]) (g : K[X]) : ℤ :=
  let P := rawTestPolynomial p
  let Q := normalize (P / EuclideanDomain.gcd P P.derivative)
  matrixSignature (hermiteMatrix Q g)

private theorem rawTestPolynomial_map {K L ι : Type*} [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] [Fintype ι] (f : K →+* L) (p : ι → K[X]) :
    rawTestPolynomial (fun i => (p i).map f) = (rawTestPolynomial p).map f := by
  have hp : cuttingPolynomial (fun i => (p i).map f) = (cuttingPolynomial p).map f := by
    simp only [cuttingPolynomial, Polynomial.natDegree_map]
    exact (map_prod (Polynomial.mapRingHom f) _ _).symm
  simp only [rawTestPolynomial, hp, derivative_map]
  by_cases hd : (cuttingPolynomial p).derivative = 0
  · simp [hd]
  · simp [hd]

private theorem hermiteMatrix_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {p : K[X]} (hp : p.Monic) (g : K[X]) :
    hermiteMatrix (p.map f) (g.map f) =
      ((hermiteMatrix p g).map f).submatrix (finCongr (Polynomial.natDegree_map f))
        (finCongr (Polynomial.natDegree_map f)) := by
  ext i j
  simp only [hermiteMatrix, Matrix.submatrix_apply, Matrix.map_apply, map_sum, finCongr_apply_coe]
  rw [← Equiv.sum_comp (finCongr (Polynomial.natDegree_map (p := p) f))]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Polynomial.coeff_map, map_modByMonic f hp, Polynomial.map_mul, Polynomial.map_pow, map_X]
  rfl

private theorem signature_submatrix_finCongr {K : Type*} [Field K] [LinearOrder K]
    {m n : ℕ} (h : m = n) (A : Matrix (Fin n) (Fin n) K) :
    matrixSignature (A.submatrix (finCongr h) (finCongr h)) = matrixSignature A := by
  subst m
  rfl

/-- Extending the coefficient field preserves all Hermite query results. -/
theorem hermiteQueryValue_map {K L ι : Type*} [Field K] [Field L]
    [LinearOrder K] [LinearOrder L] [Fintype ι] (f : K →+* L) (hf : StrictMono f)
    (p : ι → K[X]) (g : K[X]) :
    hermiteQueryValue (fun i => (p i).map f) (g.map f) = hermiteQueryValue p g := by
  let P := rawTestPolynomial p
  let Q := normalize (P / EuclideanDomain.gcd P P.derivative)
  have hd : P / EuclideanDomain.gcd P P.derivative ≠ 0 := by
    intro h
    have hP : P ≠ 0 := rawTestPolynomial_ne_zero p
    have hdvd := EuclideanDomain.gcd_dvd_left P P.derivative
    have hneq : EuclideanDomain.gcd P P.derivative ≠ 0 :=
      fun hg => hP (zero_dvd_iff.mp (hg ▸ hdvd))
    exact hP (by simpa only [h, mul_zero] using (EuclideanDomain.mul_div_cancel' hneq hdvd).symm)
  have hQ : Q.Monic := monic_normalize hd
  unfold hermiteQueryValue
  dsimp only
  rw [rawTestPolynomial_map f p, derivative_map, gcd_map, ← Polynomial.map_div, ← map_normalize]
  change matrixSignature (hermiteMatrix (Q.map f) (g.map f)) = matrixSignature (hermiteMatrix Q g)
  rw [hermiteMatrix_map f hQ, signature_submatrix_finCongr, matrixSignature_map f hf]

private theorem endSigns_map {K L ι : Type*} [Field K] [Field L]
    [LinearOrder K] [LinearOrder L] (f : K →+* L) (hf : StrictMono f)
    (p : ι → K[X]) (right : Bool) : endSigns (fun i => (p i).map f) right = endSigns p right := by
  funext i
  cases right <;> simp only [endSigns, Bool.false_eq_true, ite_false, ite_true,
    Polynomial.natDegree_map, Polynomial.leadingCoeff_map, ← map_one f, ← map_neg f,
    ← map_pow f, ← map_mul f, hf.sign_comp]

theorem hasSignature_hermiteQueryValue {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) (g : ℝ[X]) :
    HasSignature (weightedTrace (AdjoinRoot.mk (testPolynomial p) g)) (hermiteQueryValue p g) := by
  have he : hermiteQueryValue p g = matrixSignature (hermiteMatrix (testPolynomial p) g) := by
    unfold hermiteQueryValue
    rw [testPolynomial_eq_euclidean]
  rw [he]
  apply hasSignature_of_isometry (hermiteMatrix_isometry (testPolynomial_monic p) g)
  apply hasSignature_matrixSignature
  apply Matrix.IsSymm.ext
  intro i j
  simp only [hermiteMatrix, add_comm j.val i.val]

/-- A complete univariate evaluation on specialized coefficients. The
remaining parameter symbols, if any, have already been given values. -/
theorem exists_satisfying_iff_hermiteQueryValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ[X]) (accepts : (ι → SignType) → Prop) :
    (∃ x, accepts (signs p x)) ↔
      accepts (endSigns p false) ∨ accepts (endSigns p true) ∨
        ∃ target, accepts target ∧
          0 < ∑ powers : ι → Fin 3, (∏ i, indicatorCoeff (target i) (powers i)) *
            (hermiteQueryValue p (∏ i, p i ^ (powers i).val) : ℚ) :=
  exists_satisfying_iff_hermite p accepts _ (fun _ => hasSignature_hermiteQueryValue p _)

/-- The Boolean decision rule for rational coefficients. Its polynomial
operations use mathlib's noncomputable representation. -/
def rationalFeasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℚ[X]) (accepts : (ι → SignType) → Bool) : Bool :=
  decide (accepts (endSigns p false) ∨ accepts (endSigns p true) ∨
    ∃ target, accepts target ∧
      0 < ∑ powers : ι → Fin 3, (∏ i, indicatorCoeff (target i) (powers i)) *
        (hermiteQueryValue p (∏ i, p i ^ (powers i).val) : ℚ))

/-- The rational computation decides existence of a real, possibly
irrational, argument satisfying the sign tests. -/
theorem rationalFeasible_correct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℚ[X]) (accepts : (ι → SignType) → Bool) :
    rationalFeasible p accepts = true ↔
      ∃ x : ℝ, accepts (signs (fun i => (p i).map (Rat.castHom ℝ)) x) := by
  have hf : StrictMono (Rat.castHom ℝ) := Rat.cast_strictMono
  unfold rationalFeasible
  rw [decide_eq_true_eq, exists_satisfying_iff_hermiteQueryValue (fun i => (p i).map (Rat.castHom ℝ))
    (fun s => accepts s = true)]
  have hquery (powers : ι → Fin 3) :
      (∏ i, ((p i).map (Rat.castHom ℝ)) ^ (powers i).val) =
        (∏ i, p i ^ (powers i).val).map (Rat.castHom ℝ) := by
    simp only [← Polynomial.map_pow]
    exact (map_prod (Polynomial.mapRingHom (Rat.castHom ℝ)) _ _).symm
  simp only [endSigns_map _ hf, hquery, hermiteQueryValue_map _ hf]

end

#print axioms MAIS.HermiteQuery.hasSignature_hermite
#print axioms MAIS.HermiteQuery.hermite_entry_eq_sum_remainder
#print axioms MAIS.HermiteQuery.hasSignature_of_hermite_congruence
#print axioms MAIS.HermiteQuery.testPolynomial_squarefree
#print axioms MAIS.HermiteQuery.testPolynomial_roots
#print axioms MAIS.HermiteQuery.testPolynomial_eq_euclidean
#print axioms MAIS.HermiteQuery.exists_satisfying_iff_hermite
#print axioms MAIS.HermiteQuery.exists_satisfying_iff_hermite_congruences
#print axioms MAIS.HermiteQuery.hasSignature_hermiteQueryValue
#print axioms MAIS.HermiteQuery.exists_satisfying_iff_hermiteQueryValue
#print axioms MAIS.HermiteQuery.rationalFeasible_correct

end MAIS.HermiteQuery
