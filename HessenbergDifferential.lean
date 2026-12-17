module

public import HessenbergTrace

@[expose] public section

/-! Convert the truncated-geometric matrix identity to an actual real
derivative when the lower trace powers vanish. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def traceSeries (A V : Matrix ι ι ℝ) (N : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range N, C (trace (V*A^k)) * ((-1 : ℝ[X])^k*X^(k+1))

private theorem traceSeries_single (A V : Matrix ι ι ℝ) (i j : ℕ) :
    (C (trace (V*A^i)) * ((-1 : ℝ[X])^i*X^(i+1))).coeff j =
      if j = i+1 then (-1 : ℝ)^i * trace (V*A^i) else 0 := by
  rw [show (-1 : ℝ[X])^i = C ((-1 : ℝ)^i) from by simp, ← mul_assoc, ← map_mul,
    Polynomial.coeff_C_mul_X_pow]
  split <;> simp_all [mul_comm]

theorem traceSeries_zero_coeff (A V : Matrix ι ι ℝ) (N : ℕ) :
    (traceSeries A V N).coeff 0 = 0 := by
  rw [traceSeries, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [traceSeries_single A V i 0, if_neg (Nat.succ_ne_zero i).symm]

theorem traceSeries_succ_coeff (A V : Matrix ι ι ℝ) {N q : ℕ} (hq : q < N) :
    (traceSeries A V N).coeff (q+1) = (-1 : ℝ)^q * trace (V*A^q) := by
  rw [traceSeries, Polynomial.finsetSum_coeff]
  simp_rw [traceSeries_single A V]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr hq)]
  · simp
  · intro i _ hi
    exact if_neg (fun he => hi (Nat.succ.inj he).symm)

theorem lowerTrace_variation (A V : Matrix ι ι ℝ) (q : ℕ)
    (hV : ∀ k < q, trace (V*A^k) = 0) :
    ((additiveVarPencil A V).coeff 1).coeff (q+1) = (-1 : ℝ)^q * trace (V*A^q) := by
  let T := traceSeries A V (q+2)
  let D := det (1+(X : ℝ[X]) • polyLift A)
  have hD : D.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (det (1 + (X : ℝ[X]) • A.map C)).eval 0 = _
    rw [eval_det_add_X_smul, Matrix.det_one, Polynomial.eval_one]
  have hT (i : ℕ) (hi : i ≤ q) : T.coeff i = 0 := by
    cases i with
    | zero => exact traceSeries_zero_coeff _ _ _
    | succ i =>
      change (traceSeries A V (q+2)).coeff (i+1) = _
      rw [traceSeries_succ_coeff A V (by omega), hV i (by omega), mul_zero]
  rw [additiveVarPencil_coeff A V (show q+1 < q+2 by omega)]
  change (T*D).coeff (q+1) = _
  rw [Polynomial.coeff_mul, Finset.sum_eq_single_of_mem (q+1,0) (Finset.mem_antidiagonal.mpr (by simp))]
  · rw [hD,mul_one]
    exact traceSeries_succ_coeff _ _ (by omega)
  · intro a ha hn
    obtain ⟨u,v⟩ := a
    have hh := Finset.mem_antidiagonal.mp ha
    have hu : u ≤ q := by
      change u+v = q+1 at hh
      by_contra! ht
      apply hn
      exact Prod.ext (by omega) (by omega)
    rw [hT u hu,zero_mul]

private theorem additiveVarPencil_eval (A V : Matrix ι ι ℝ) (s : ℝ) :
    (additiveVarPencil A V).eval (C s) = det (1 + (X : ℝ[X]) • polyLift (A+s • V)) := by
  let F : ℝ[X][X] →+* ℝ[X] := evalRingHom (C s)
  change F (additiveVarPencil A V) = _
  rw [additiveVarPencil, RingHom.map_det]
  congr 1
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, polyLift,
    RingHom.mapMatrix_apply, F, coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.map_apply]
  ring

theorem characteristic_additive_directional (A V : Matrix ι ι ℝ) (j : ℕ) :
    HasDerivAt (fun s : ℝ => plusCoefficient (A+s • V) j)
      (((additiveVarPencil A V).coeff 1).coeff j) 0 := by
  let Q := coefficientLine (additiveVarPencil A V) j
  have h := Q.hasDerivAt (0 : ℝ)
  have hQ (s : ℝ) : Q.eval s = plusCoefficient (A+s • V) j := by
    change (coefficientLine (additiveVarPencil A V) j).eval s = _
    rw [coefficientLine_eval, additiveVarPencil_eval]
    rfl
  have hD : Q.derivative.eval 0 = ((additiveVarPencil A V).coeff 1).coeff j := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp only [zero_add, Nat.cast_zero, mul_one, Q, coefficientLine_coeff]
  simp_rw [hQ,hD] at h
  exact h

theorem hessenberg_pivot_directional {m : ℕ} {A V : Matrix (Fin m) (Fin m) ℝ} (q : ℕ)
    (hA : upperBand 1 A) (hV : upperBand (-(q:ℤ)) V) :
    HasDerivAt (fun s : ℝ => plusCoefficient (A+s • V) (q+1))
      ((-1 : ℝ)^q * trace (V*A^q)) 0 := by
  have H := characteristic_additive_directional A V (q+1)
  rw [lowerTrace_variation A V q] at H
  · exact H
  · intro k hk
    have hv : upperBand (1-((q+1 : ℕ):ℤ)) V := by
      change upperBand (1-((q+1 : ℕ):ℤ)) V
      simpa [Nat.cast_succ, sub_add_eq_sub_sub] using hV
    exact hessenberg_trace_vanish hA hv (by omega)

#print axioms IE28.lowerTrace_variation
#print axioms IE28.hessenberg_pivot_directional

end
end IE28
