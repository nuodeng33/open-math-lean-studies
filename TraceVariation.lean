module

public import TraceKernel
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Degree.Units

@[expose] public section

/-! The exact bivariate first variation used in IE28 §2.
The inner variable is the spectral variable u; the outer variable is
the weight perturbation t. No differentiability is assumed. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def polyLift {R : Type*} [CommRing R] : Matrix ι ι R →+* Matrix ι ι R[X] :=
  (C : R →+* R[X]).mapMatrix

private theorem linear_det {R : Type*} [CommRing R]
    (A B G : Matrix ι ι R) (hG : G * A = 1) (hdet : A.det = 1) :
    (det (polyLift A + (X : R[X]) • polyLift B)).coeff 1 = trace (B * G) := by
  have hBA : (B * G) * A = B := by rw [Matrix.mul_assoc, hG, Matrix.mul_one]
  have h : (1 + (X : R[X]) • polyLift (B * G)) * polyLift A =
      polyLift A + (X : R[X]) • polyLift B := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← map_mul, hBA]
  rw [← h, Matrix.det_mul]
  change (_ * ((C : R →+* R[X]).mapMatrix A).det).coeff 1 = _
  have hmap : ((C : R →+* R[X]).mapMatrix A).det = (1 : R[X]) := by
    rw [← RingHom.map_det, hdet]
    exact map_one (C : R →+* R[X])
  rw [hmap, mul_one]
  exact Matrix.coeff_det_one_add_X_smul_one (B * G)

def traceVariation (L V : Matrix ι ι ℝ) : ℝ[X] :=
  (det (polyLift (1 + (X : ℝ[X]) • polyLift L) +
    (X : ℝ[X][X]) • polyLift ((X : ℝ[X]) • polyLift (V * L)))).coeff 1

theorem traceVariation_sum (L V : Matrix ι ι ℝ) {N : ℕ} (hL : L ^ N = 0) :
    traceVariation L V = ∑ i ∈ Finset.range N,
      C (trace (V * L ^ (i + 1))) * ((-1 : ℝ[X]) ^ i * X ^ (i + 1)) := by
  let Z : Matrix ι ι ℝ[X] := (-X : ℝ[X]) • polyLift L
  let A : Matrix ι ι ℝ[X] := 1 + (X : ℝ[X]) • polyLift L
  let G := ∑ i ∈ Finset.range N, Z ^ i
  have hZN : Z ^ N = 0 := by
    dsimp [Z]
    rw [smul_pow, ← map_pow, hL, map_zero, smul_zero]
  have hA : A = 1 - Z := by simp [A, Z, sub_eq_add_neg]
  have hG : G * A = 1 := by
    change (∑ i ∈ Finset.range N, Z ^ i) * A = _
    rw [hA, geom_sum_mul_neg, hZN, sub_zero]
  have hu : IsUnit A.det := by
    refine IsUnit.of_mul_eq_one G.det ?_
    rw [← Matrix.det_mul, mul_eq_one_comm.mp hG, Matrix.det_one]
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp hu
  have hdet : A.det = 1 := by
    have hv : A.det.eval 0 = 1 := by
      change (det (1 + (X : ℝ[X]) • L.map C)).eval 0 = _
      rw [eval_det_add_X_smul, Matrix.det_one, Polynomial.eval_one]
    have haa : a = 1 := by simpa [← ha] using hv
    rw [← ha, haa, map_one]
  unfold traceVariation
  rw [show 1 + (X : ℝ[X]) • polyLift L = A from rfl, linear_det _ _ _ hG hdet]
  simp only [G, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show Z ^ i = (-X : ℝ[X]) ^ i • polyLift (L ^ i) from by
    dsimp [Z]; rw [smul_pow, map_pow]]
  rw [Matrix.smul_mul, Matrix.mul_smul, ← map_mul, mul_assoc V, ← pow_succ',
    Matrix.trace_smul, Matrix.trace_smul]
  change (X : ℝ[X]) • ((-X : ℝ[X]) ^ i • trace ((V * L ^ (i + 1)).map C)) = _
  rw [← AddMonoidHom.map_trace (C : ℝ →+* ℝ[X])]
  simp only [smul_eq_mul, ← neg_one_mul (X : ℝ[X]), mul_pow]
  rw [pow_succ (X : ℝ[X]) i]
  ring

theorem traceVariation_coeff (L V : Matrix ι ι ℝ) {N q : ℕ}
    (hL : L ^ N = 0) (hq : q < N) :
    (traceVariation L V).coeff (q+1) = (-1 : ℝ)^q * trace (V * L ^ (q+1)) := by
  rw [traceVariation_sum L V hL, Polynomial.finsetSum_coeff]
  have h (i : ℕ) : (C (trace (V * L ^ (i + 1))) * ((-1 : ℝ[X]) ^ i * X ^ (i + 1))).coeff (q+1) =
      if q+1 = i+1 then (-1 : ℝ)^i * trace (V * L ^ (i+1)) else 0 := by
    rw [show (-1 : ℝ[X]) ^ i = C ((-1 : ℝ) ^ i) from by simp,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split <;> simp_all [mul_comm]
  simp_rw [h]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr hq)]
  · simp
  · intro i _ hi
    exact if_neg (fun he => hi (Nat.succ.inj he).symm)

theorem ordinary_coefficient_variation {n : ℕ} (c w : Fin (n+1) → ℝ)
    (hc : Function.Injective c) {q : ℕ} (hq : q < n+1) :
    (traceVariation (ordinaryL c) (diagonal w)).coeff (q+1) =
      (-1 : ℝ)^q * trace (diagonal w * ordinaryL c ^ (q+1)) :=
  traceVariation_coeff _ _ (by simpa using ordinaryL_pow_card_eq_zero c hc) hq

theorem normalized_variation_injective {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (w : Fin (n+1) → ℝ) (hw : w 0 = 0)
    (hz : ∀ j : Fin (n+1), 0 < j.val →
      (traceVariation (ordinaryL c) (diagonal w)).coeff j.val = 0) : w = 0 := by
  have H (j : Fin (n+1)) (hj : 0 < j.val) :
      trace (diagonal w * ordinaryL c ^ j.val) = 0 := by
    have he : j.val - 1 + 1 = j.val := by omega
    have hh := ordinary_coefficient_variation c w hc (q := j.val-1) (by have := j.isLt; omega)
    rw [he, hz j hj] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨a, ha⟩ := (trace_common_kernel c hc w).mp H
  funext i
  calc
    w i = a := ha i
    _ = 0 := (ha 0).symm.trans hw


#print axioms IE28.traceVariation_sum
#print axioms IE28.ordinary_coefficient_variation
#print axioms IE28.normalized_variation_injective

end
end IE28
