import QuarterRankMatrixDef
namespace MultiplicationBudget.BReflection.QuarterRank
open Matrix Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
-- Generated optional proof-search branches; all actual proof diagnostics remain errors.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]
/-- Fixed first 3-column determinant; original sample nonzero over Q. -/
def rankD {R:Type} [CommRing R] [Algebra ℚ R] (b:Fin 10→R) := (rankB b).submatrix (fun i:Fin 3=>i) (fun j:Fin 3=>Fin.castLE (by decide :3≤5) j) |>.det
lemma rankD_sample : rankD (![1,2,3,4,5,6,7,8,9,10]:Fin 10→ℚ)=152 := by
  norm_num [rankD,Matrix.det_fin_three,rankB]

omit [CharZero E] in
lemma B00_form (b:Fin 10→E) : rankB b 0 0=-4*(b 0) := by simp [rankB]
omit [CharZero E] in
lemma B10_affine6 (b:Fin 10→E) : rankB b 1 0=rankB (Function.update b 6 0) 1 0+(4)*b 6 := by
  simp [rankB,Function.update]
  ring
omit [CharZero E] in
lemma B11_affine1 (b:Fin 10→E) : rankB b 1 1=rankB (Function.update b 1 0) 1 1+(-1)*b 1 := by
  simp [rankB,Function.update]
  ring
omit [CharZero E] in
lemma B12_affine6 (b:Fin 10→E) : rankB b 1 2=rankB (Function.update b 6 0) 1 2+(-2*(b 0) - 4*(b 4) + 4*(b 8))*b 6 := by
  simp [rankB,Function.update]
  ring
omit [CharZero E] in
lemma B20_affine1 (b:Fin 10→E) : rankB b 2 0=rankB (Function.update b 1 0) 2 0+(-1)*b 1 := by
  simp [rankB,Function.update]
  ring
omit [CharZero E] in
lemma B00_indep1 (b:Fin 10→E) : rankB b 0 0=rankB (Function.update b 1 0) 0 0 := by simp [rankB,Function.update]
omit [CharZero E] in
lemma B00_indep6 (b:Fin 10→E) : rankB b 0 0=rankB (Function.update b 6 0) 0 0 := by simp [rankB,Function.update]
omit [CharZero E] in
lemma B01_indep1 (b:Fin 10→E) : rankB b 0 1=rankB (Function.update b 1 0) 0 1 := by simp [rankB,Function.update]
omit [CharZero E] in
lemma B01_indep6 (b:Fin 10→E) : rankB b 0 1=rankB (Function.update b 6 0) 0 1 := by simp [rankB,Function.update]
omit [CharZero E] in
lemma B02_indep1 (b:Fin 10→E) : rankB b 0 2=rankB (Function.update b 1 0) 0 2 := by simp [rankB,Function.update]
omit [CharZero E] in
lemma B02_indep6 (b:Fin 10→E) : rankB b 0 2=rankB (Function.update b 6 0) 0 2 := by simp [rankB,Function.update]
omit [CharZero E] in
lemma B10_indep1 (b:Fin 10→E) : rankB b 1 0=rankB (Function.update b 1 0) 1 0 := by simp [rankB,Function.update]
omit [CharZero E] in
lemma B12_indep1 (b:Fin 10→E) : rankB b 1 2=rankB (Function.update b 1 0) 1 2 := by simp [rankB,Function.update]

omit [CharZero E] in
lemma B02_affine3 (b:Fin 10→E) : rankB b 0 2=rankB (Function.update b 3 0) 0 2+2*b 3 := by
  simp [rankB,Function.update]
  ring

omit [CharZero E] in
lemma B02_zeroA (b:Fin 10→E) (ha:b 0=0) : rankB b 0 2 = 2*(b 2*b 8-b 2*b 4+b 3+b 8^2-2*b 8*b 4+b 4^2) := by
  simp [rankB,ha]
  ring


#print axioms rankD_sample

end
end MultiplicationBudget.BReflection.QuarterRank
