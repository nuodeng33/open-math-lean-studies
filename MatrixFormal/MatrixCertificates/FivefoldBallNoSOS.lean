import MatrixCertificates.FivefoldBallWitness
import MatrixCertificates.MultiplicationFivefoldSOS

namespace MultiplicationBudget.FivefoldWitness
open Polynomial Rank32 FivefoldSlice FivefoldOcticGuard FivefoldSOS
open private MultiplicationBudget.FivefoldWitness.rationalWire
  MultiplicationBudget.FivefoldWitness.wire_real from MatrixCertificates.FivefoldBallWitness

/-! Normalize the witness quartic and octic registers over ℚ, propagating
their lower degree corrections into the later factors and the readout. -/
private def normalized : Fin 35 → ℚ :=
  let z := weights
  let g := z 0 + z 1
  let β := z 0 * z 1
  let a := z 2
  let b := z 3 + β
  let e := z 4
  let d := z 5 + β
  let B := (b+d+1)/2
  let D := (b+d-1)/2
  let A := B*(a+e)-(a*d+b*e-g*b*d+g*B*D)
  let E := a+e-A
  let m := b*d-B*D
  let n := a*e-A*E
  let r (i j k : Fin 35) := z i+z j*β+z k*n
  let t (i j : Fin 35) := z i+z j*m
  ![g,0,A,B,E,D,z 6,z 7+β,z 8,z 9+n+z 10*β,z 10+m,
    z 11,z 12+β,z 13,r 14 15 16,t 15 16,z 16,z 17,r 18 19 20,t 19 20,z 20,z 21,
    z 22,r 23 24 25,t 24 25,z 25,z 26,z 27,z 28,r 29 30 31,t 30 31,z 31,z 32,z 33,z 34]

private def pivot (z : Fin 35 → ℚ) : ℚ :=
  z 2*z 5+z 3*z 4-z 0*(z 3*z 5+z 0*(z 2+z 4))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem normalize_checks :
    MultiplicationBudget.FivefoldWitness.rationalWire normalized = MultiplicationBudget.FivefoldWitness.rationalWire weights ∧ normalized 1 = 0 ∧
      normalized 3 = normalized 5 + 1 ∧ pivot normalized < -9 := by decide +kernel

private noncomputable def z (i : Fin 35) : ℝ := (normalized i : ℝ)

private theorem normalized_regular : z 1=0 ∧ z 3=z 5+1 ∧ K z≠0 ∧
    ∀ i : Fin 33, witness.val i = (wire .square16 (fun j=>C (z j)) X).coeff i := by
  obtain ⟨eq,one,unit,k⟩ := normalize_checks
  refine ⟨?_,?_,?_,?_⟩
  · change (normalized 1 : ℝ) = 0
    exact_mod_cast one
  · change (normalized 3 : ℝ) = (normalized 5 : ℝ)+1
    exact_mod_cast unit
  · have hk : (pivot normalized : ℝ) < -9 := by exact_mod_cast k
    have cast : (pivot normalized : ℝ) = K z := by simp [pivot,K,z]
    rw [cast] at hk
    linarith only [hk]
  · intro i
    change witness.val i = (wire .square16 (fun j=>C ((normalized j):ℝ)) X).coeff i
    rw [witness_square16,MultiplicationBudget.FivefoldWitness.wire_real,
      MultiplicationBudget.FivefoldWitness.wire_real,eq]

theorem witness_regular : witness ∈ regularSlice := by
  exact ⟨.square16,z,normalized_regular⟩

private theorem witness_relBall : witness ∈ relBall (highRows center.val) ((1:ℝ)/2^80) := by
  change (∑ j : Fin 28, (highRows witness.val j - highRows center.val j)^2) < _
  calc
    _ ≤ ∑ _ : Fin 28, ((1:ℝ)/2^97)^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [←sq_abs (highRows witness.val j-highRows center.val j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (witness_inside.2.2 ⟨j.val+5,by omega⟩).le _
    _ < _ := by norm_num

/-- Already the square16 shape has a regular witness inside the proposed
squared-distance cutoff. Its denominator-cleared gap admits no certificate. -/
theorem no_square16_certificate :
    IsEmpty (Certificate .square16 (highRows center.val) ((1:ℝ)/2^80)) := by
  constructor
  intro cert
  obtain ⟨one,unit,k,rows⟩ := normalized_regular
  obtain ⟨x,kg,n⟩ := numerator_equations .square16 z one unit witness rows
  let y := highRows center.val
  let ε := (1:ℝ)/2^80
  have nonneg := cert.nonnegative x
  change 0 ≤ MvPolynomial.eval x (gap .square16 y ε) at nonneg
  simp only [gap,map_sub,map_mul,map_sum,map_pow,MvPolynomial.eval_C,kg,n] at nonneg
  have eq : (∑ j : Fin 28, (K z*highRows witness.val j-K z*y j)^2)-ε^2*K z^2 =
      K z^2*((∑ j : Fin 28, (highRows witness.val j-y j)^2)-ε^2) := by
    rw [mul_sub,Finset.mul_sum]
    simp only [←mul_sub,mul_pow]; ring
  rw [eq] at nonneg
  exact (not_lt_of_ge (sub_nonneg.mp (nonneg_of_mul_nonneg_right nonneg (sq_pos_of_ne_zero k))))
    witness_relBall

end MultiplicationBudget.FivefoldWitness

#print axioms MultiplicationBudget.FivefoldWitness.witness_regular
#print axioms MultiplicationBudget.FivefoldWitness.no_square16_certificate
