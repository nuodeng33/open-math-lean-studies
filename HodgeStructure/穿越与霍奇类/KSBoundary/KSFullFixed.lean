import KSFullBoundary

namespace KSShear
open KSClifford KSFinal Finset
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

/-- A variable negative axis. -/
def T (u v : K) : A K :=
  !![0,0,u,v; 0,0,v,-u; -u,-v,0,0; -v,u,0,0]

def axes (u v : K) : Fin 4 → A K := ![X K,Y 0,Z 0,T u v]

def signature (K : Type*) [Field K] : Fin 4 → K := ![1,1,1,-1]

theorem tSquare (u v : K) (h : u^2 + v^2 = 1) :
    T u v * T u v = -(1:A K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, Matrix.mul_apply,Fin.sum_univ_four] <;>
      first | ring1 | linear_combination -h

theorem tAnti (u v : K) (i : Fin 3) :
    threeAxis (0:K) i * T u v = -(T u v * threeAxis (0:K) i) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [threeAxis,X,Y,Z,T,Matrix.mul_apply,Fin.sum_univ_four]

theorem tCompat (u v : K) : (T u v * C K)ᵀ = -(T u v * C K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,C]

theorem fourAnti (u v : K) (i j : Fin 4) (h : i ≠ j) :
    axes u v i * axes u v j = -(axes u v j * axes u v i) := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact antiXY 0
  · exact antiXZ 0
  · exact tAnti u v 0
  · exact reverseNeg (antiXY 0)
  · exact (h rfl).elim
  · exact antiYZ 0
  · exact tAnti u v 1
  · exact reverseNeg (antiXZ 0)
  · exact reverseNeg (antiYZ 0)
  · exact (h rfl).elim
  · exact tAnti u v 2
  · exact reverseNeg (tAnti u v 0)
  · exact reverseNeg (tAnti u v 1)
  · exact reverseNeg (tAnti u v 2)
  · exact (h rfl).elim

def four (u v : K) (h : u^2 + v^2 = 1) : KSClifford.System K (Fin 4) (Fin 4) where
  χ := C K
  dual := -C K
  inverse := by rw [mul_neg,(validC K).2,neg_neg]
  inverse' := by rw [neg_mul,(validC K).2,neg_neg]
  skew := (validC K).1
  E := axes u v
  ν := signature K
  nz i := by fin_cases i <;> simp [signature]
  sq i := by
    fin_cases i
    · exact (squares (0:K) 0).trans (one_smul K (1:A K)).symm
    · exact (squares (0:K) 1).trans (one_smul K (1:A K)).symm
    · exact (zSquare (0:K)).trans (one_smul K (1:A K)).symm
    · exact (tSquare _ _ h).trans (neg_one_smul K (1:A K)).symm
  anti := fourAnti u v
  compat i := by
    fin_cases i
    · exact compatible (0:K) 0
    · exact compatible (0:K) 1
    · exact zCompat (0:K)
    · exact tCompat u v

def fourFam (u v : K) (h : u^2 + v^2 = 1) : KSFinal.Family K (Fin 4) (A K) where
  E := axes u v
  ν := signature K
  nz := (four u v h).nz
  sq := (four u v h).sq
  anti := fourAnti u v

theorem periodFixed (u v : K) : J (0:K) * T u v = T u v * J (0:K) := by
  have h : Z (0:K) * T u v = -(T u v * Z 0) := tAnti u v 2
  have k : Y (0:K) * T u v = -(T u v * Y 0) := tAnti u v 1
  rw [J,Matrix.mul_assoc,h,mul_neg,←Matrix.mul_assoc,k,neg_mul,neg_neg,Matrix.mul_assoc]

theorem metricFixed (K : Type*) [Field K] : J (0:K) * polar K = 1 := by
  rw [positiveMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end
end KSShear
