module

public import SignBudget.Compiler
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# Removing the cosine nodes

The score is the specialization of a single multivariate polynomial over
`ℚ[X]`. The coefficient-ring variable is the gap, while the multivariate
variables are the program parameters. Its definition has no roots of
unity or choices of real witnesses.
-/

set_option autoImplicit false
open Polynomial Finset
open scoped Polynomial
noncomputable section
namespace SignBudget.Pencil

def errorsPoly {R : Type} [CommRing R] (p : ℕ) (P : R[X]) : R[X] :=
  (P-1)^(2*p) + (P.comp (-X) + 1)^(2*p)

theorem errorsPoly_degree {n p : ℕ} {P : Poly} (hn : P.natDegree ≤ n) :
    (errorsPoly p P).natDegree ≤ 2*p*n := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_pow_le.trans
    apply Nat.mul_le_mul_left
    exact (natDegree_sub_le _ _).trans (max_le hn (by simp))
  · apply natDegree_pow_le.trans
    apply Nat.mul_le_mul_left
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_comp_le.trans (by simpa using hn)) (by simp)

/-- The zeroth Fourier mode, shifted to index `d`. -/
theorem sum_is_center (N d : ℕ) {P : Poly}
    (hP : P.natDegree ≤ d) (hN : 2*d < N) (δ : ℝ) :
    ∑ i ∈ range N, ((P.eval (site δ (phase N^i).re) : ℝ):ℂ) =
      (N:ℂ)*(wrapped d δ P).coeff d := by
  have hQ := (wrapped_degree d δ P).trans_lt hN
  rw [← coefficient_average hQ (show d < N by omega)]
  apply sum_congr rfl
  intro i _
  have hz : ‖phase N^i‖ = 1 := by simp [norm_pow,phase_norm]
  rw [wrapped_eval hP _ hz,mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ (phase_nonzero N)))]

theorem moment_center (n p : ℕ) (δ : ℝ) {P : Poly} (hn : P.natDegree ≤ n) :
    (moment n p δ P : ℂ) =
      (count n p:ℂ)*(wrapped (2*p*n) δ (errorsPoly p P)).coeff (2*p*n) := by
  have hN : 2*(2*p*n) < count n p := by
    unfold count
    rw [show 2*(2*p*n) = 4*p*n by ring]
    omega
  rw [← sum_is_center _ _ (errorsPoly_degree hn) hN]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [moment,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  simp [errorsPoly,nodes]

namespace Center
variable {R T : Type} [CommRing R] [CommRing T]

def lift (d : ℕ) (a b : R) (Q : R[X]) : R[X] :=
  ∑ k ∈ range (d+1), C (Q.coeff k) * X^(d-k) *
    (C a * X + C b * (X^2+1))^k

theorem lift_map (f : R →+* T) (d : ℕ) (a b : R) (Q : R[X]) :
    Polynomial.map f (lift d a b Q) =
      lift d (f a) (f b) (Polynomial.map f Q) := by
  change mapRingHom f _ = _
  unfold lift
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change Polynomial.map f _ = _
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_pow, coeff_map]

theorem lift_complex (d : ℕ) (δ : ℝ) (Q : Poly) :
    Polynomial.map Complex.ofRealHom (lift d ((1+δ)/2) ((1-δ)/4) Q) =
      wrapped d δ Q := by
  rw [lift_map]
  unfold lift wrapped cosTop
  apply sum_congr rfl
  intro i _
  rw [coeff_map]
  rfl

theorem errorsPoly_map (f : R →+* T) (p : ℕ) (P : R[X]) :
    Polynomial.map f (errorsPoly p P) = errorsPoly p (Polynomial.map f P) := by
  simp only [errorsPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_comp, Polynomial.map_one, Polynomial.map_neg, Polynomial.map_X]

theorem moment_real (n p : ℕ) (δ : ℝ) {P : Poly} (hn : P.natDegree ≤ n) :
    moment n p δ P =
      (count n p:ℝ)*(lift (2*p*n) ((1+δ)/2) ((1-δ)/4) (errorsPoly p P)).coeff (2*p*n) := by
  apply Complex.ofReal_injective
  rw [moment_center n p δ hn, ← lift_complex,coeff_map, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rfl

open Compiler

/-- A polynomial in the multiplication weights with coefficient
polynomials in the gap. -/
abbrev Params (m : ℕ) := MvPolynomial (Fin (width m)) ℚ[X]

def universal (m : ℕ) : (Params m)[X] :=
  readout X (fun j i => C (slots m MvPolynomial.X j i)) m

def atGap (δ : ℝ) : ℚ[X] →+* ℝ := eval₂RingHom (Rat.castHom ℝ) δ

def specialize (m : ℕ) (δ : ℝ) (z : Fin (width m) → ℝ) : Params m →+* ℝ :=
  (MvPolynomial.eval z).comp (MvPolynomial.map (atGap δ))

theorem specialize_C (m : ℕ) (δ : ℝ) (z : Fin (width m) → ℝ) (P : ℚ[X]) :
    specialize m δ z (MvPolynomial.C P) = atGap δ P := by
  simp [specialize]

theorem atGap_C (δ : ℝ) (q : ℚ) : atGap δ (C q) = (q:ℝ) := eval₂_C _ _
theorem atGap_X (δ : ℝ) : atGap δ X = δ := eval₂_X _ _

theorem universal_map (m : ℕ) (δ : ℝ) (z : Fin (width m) → ℝ) :
    Polynomial.map (specialize m δ z) (universal m) =
      readout X (weights (slots m z)) m := by
  let f := specialize m δ z
  have hX : mapRingHom f X = X := map_X _
  have hc : (fun j i => mapRingHom f (C (slots m MvPolynomial.X j i))) =
      weights (slots m z) := by
    funext j i
    change Polynomial.map f (C _) = C _
    rw [Polynomial.map_C]
    simp only [slots]
    split <;> simp [f,specialize]
  change mapRingHom f (universal _) = _
  rw [universal,readout_map (R := (Params m)[X]) (T := Poly) (mapRingHom f)
    X (fun j i => C (slots m MvPolynomial.X j i)) m,hX,hc]

end Center

open Center

/-- A rational coefficient algorithm with the gap left symbolic.
No trigonometric values enter the formula. -/
def rationalScore (m p : ℕ) : Params m :=
  let d := 2*p*2^m
  let a := MvPolynomial.C (σ := Fin (width m)) ((1+X) * C (1/2 : ℚ))
  let b := MvPolynomial.C (σ := Fin (width m)) ((1-X) * C (1/4 : ℚ))
  (count (2^m) p) * (Center.lift d a b (errorsPoly p (universal m))).coeff d

theorem rationalScore_eval (m p : ℕ) (δ : ℝ) (z : Fin (width m) → ℝ) :
    specialize m δ z (rationalScore m p) = MvPolynomial.eval z (score m p δ) := by
  have ha : specialize m δ z (MvPolynomial.C ((1+X) * C (1/2 : ℚ))) =
      (1+δ)/2 := by
    rw [specialize_C,map_mul,map_add,map_one,atGap_X,atGap_C]
    push_cast
    ring
  have hb : specialize m δ z (MvPolynomial.C ((1-X) * C (1/4 : ℚ))) =
      (1-δ)/4 := by
    rw [specialize_C,map_mul,map_sub,map_one,atGap_X,atGap_C]
    push_cast
    ring
  have hN := (Compiler.readout_feasible (Compiler.slots m z) m).bound
  simp only [rationalScore]
  rw [map_mul,map_natCast,← coeff_map,lift_map,ha,hb,
    errorsPoly_map,universal_map,score_eval,moment_real _ _ _ hN]

/-- Identity of multivariate polynomials, valid at every real gap. -/
theorem rationalScore_eq (m p : ℕ) (δ : ℝ) :
    MvPolynomial.map (atGap δ) (rationalScore m p) = score m p δ := by
  apply MvPolynomial.funext
  intro z
  exact rationalScore_eval m p δ z

/-- For a rational gap the whole score has rational coefficients. -/
theorem rationalScore_at_rat (m p : ℕ) (δ : ℚ) :
    MvPolynomial.map (Rat.castHom ℝ)
      (MvPolynomial.map (evalRingHom δ) (rationalScore m p)) =
      score m p (δ:ℝ) := by
  have he : (Rat.castHom ℝ).comp (evalRingHom δ) = atGap (δ:ℝ) := by
    apply DFunLike.ext
    intro P
    exact (eval₂_at_apply (Rat.castHom ℝ) δ).symm
  rw [MvPolynomial.map_map,he,rationalScore_eq]

end SignBudget.Pencil
