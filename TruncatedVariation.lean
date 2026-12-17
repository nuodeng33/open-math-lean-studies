module

public import ConfluentHessenberg
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-! First characteristic coefficient variation at an arbitrary base:
finite geometric inversion in ℝ[X]/(X^N), with exact coefficient descent.
This lets sparse trace powers replace permutations of principal minors. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem linear_det_general {R : Type*} [CommRing R]
    (A B G : Matrix ι ι R) (hG : G * A = 1) :
    (det (polyLift A + (X : R[X]) • polyLift B)).coeff 1 = trace (B * G) * A.det := by
  have hBA : (B * G) * A = B := by rw [Matrix.mul_assoc, hG, Matrix.mul_one]
  have h : (1 + (X : R[X]) • polyLift (B * G)) * polyLift A =
      polyLift A + (X : R[X]) • polyLift B := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← map_mul, hBA]
  rw [← h, Matrix.det_mul]
  change (_ * ((C : R →+* R[X]).mapMatrix A).det).coeff 1 = _
  rw [← RingHom.map_det, Polynomial.coeff_mul_C]
  exact congrArg (fun r => r * A.det) (Matrix.coeff_det_one_add_X_smul_one (B * G))

def additiveVarPencil (A V : Matrix ι ι ℝ) : ℝ[X][X] :=
  det (polyLift (1 + (X : ℝ[X]) • polyLift A) +
    (X : ℝ[X][X]) • polyLift ((X : ℝ[X]) • polyLift V))

private theorem coeff_lt_of_quot_eq {N j : ℕ} (hj : j < N) {P Q : ℝ[X]}
    (h : Ideal.Quotient.mk (Ideal.span ({X^N} : Set ℝ[X])) P =
      Ideal.Quotient.mk (Ideal.span ({X^N} : Set ℝ[X])) Q) :
    P.coeff j = Q.coeff j := by
  have hh := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h
  obtain ⟨S,hS⟩ := Ideal.mem_span_singleton.mp hh
  have H := congrArg (fun p : ℝ[X] => p.coeff j) hS
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hj)] at H
  exact sub_eq_zero.mp H

set_option maxHeartbeats 1600000 in
theorem additiveVarPencil_coeff {N j : ℕ} (A V : Matrix ι ι ℝ) (hj : j < N) :
    ((additiveVarPencil A V).coeff 1).coeff j =
      ((∑ k ∈ Finset.range N, C (trace (V * A^k)) * ((-1 : ℝ[X])^k * X^(k+1))) *
        det (1 + (X : ℝ[X]) • polyLift A)).coeff j := by
  let I : Ideal ℝ[X] := Ideal.span ({X^N} : Set ℝ[X])
  let Q := ℝ[X] ⧸ I
  let π : ℝ[X] →+* Q := Ideal.Quotient.mk I
  let πM : Matrix ι ι ℝ[X] →+* Matrix ι ι Q := π.mapMatrix
  let Z : Matrix ι ι ℝ[X] := (-X : ℝ[X]) • polyLift A
  let A₁ : Matrix ι ι ℝ[X] := 1 + (X : ℝ[X]) • polyLift A
  let B₁ : Matrix ι ι ℝ[X] := (X : ℝ[X]) • polyLift V
  let G := ∑ k ∈ Finset.range N, Z^k
  have hX : π ((X : ℝ[X])^N) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hZ : πM (Z^N) = 0 := by
    rw [show Z ^ N = (-X : ℝ[X]) ^ N • polyLift (A ^ N) from by
      dsimp [Z]
      rw [smul_pow, map_pow]]
    ext i l : 1
    change π ((-X : ℝ[X]) ^ N * polyLift (A^N) i l) = 0
    rw [show (-X : ℝ[X]) ^ N = (-1)^N * X^N from by rw [← mul_pow, neg_one_mul],
      map_mul, map_mul, hX, mul_zero, zero_mul]
  have hGA : πM G * πM A₁ = 1 := by
    have hA : A₁ = 1-Z := by simp [A₁,Z,sub_eq_add_neg]
    rw [← map_mul, hA]
    change πM ((∑ k ∈ Finset.range N, Z^k) * (1-Z)) = _
    rw [geom_sum_mul_neg, map_sub, hZ, map_one, sub_zero]
  have htrace : trace (B₁ * G) =
      ∑ k ∈ Finset.range N, C (trace (V*A^k)) * ((-1 : ℝ[X])^k*X^(k+1)) := by
    simp only [G, Finset.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro k _
    change trace (((X : ℝ[X]) • polyLift V) * Z^k) = _
    rw [show Z^k = (-X : ℝ[X])^k • polyLift (A^k) from by dsimp [Z]; rw [smul_pow,map_pow]]
    rw [Matrix.smul_mul, Matrix.mul_smul, ← map_mul, Matrix.trace_smul, Matrix.trace_smul]
    change (X : ℝ[X]) • ((-X : ℝ[X])^k • trace ((V*A^k).map C)) = _
    rw [← AddMonoidHom.map_trace (C : ℝ →+* ℝ[X])]
    simp only [smul_eq_mul, ← neg_one_mul (X : ℝ[X]),mul_pow, pow_succ (X : ℝ[X]) k]
    ring
  apply coeff_lt_of_quot_eq hj
  change π ((additiveVarPencil A V).coeff 1) = π (_ * A₁.det)
  rw [← htrace]
  have hP :
      ((Polynomial.mapRingHom π).mapMatrix
        (polyLift A₁ + (X : ℝ[X][X]) • polyLift B₁)) =
      polyLift (πM A₁) + (X : Q[X]) • polyLift (πM B₁) := by
    ext i l : 1
    simp [πM,polyLift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hM : (additiveVarPencil A V).map π =
      det (polyLift (πM A₁) + (X : Q[X]) • polyLift (πM B₁)) := by
    change Polynomial.mapRingHom π (det (polyLift A₁ + (X : ℝ[X][X]) • polyLift B₁)) = _
    calc
      _ = ((Polynomial.mapRingHom π).mapMatrix
        (polyLift A₁ + (X : ℝ[X][X]) • polyLift B₁)).det :=
        @RingHom.map_det ι _ _ ℝ[X][X] _ Q[X] _
          (Polynomial.mapRingHom π : ℝ[X][X] →+* Q[X])
          (polyLift A₁ + (X : ℝ[X][X]) • polyLift B₁)
      _ = _ := congrArg (fun M : Matrix ι ι Q[X] => M.det) hP
  rw [← Polynomial.coeff_map, hM, linear_det_general _ _ _ hGA, map_mul,
    ← πM.map_mul, AddMonoidHom.map_trace π, RingHom.map_det]
  rfl

#print axioms IE28.additiveVarPencil_coeff

end
end IE28
