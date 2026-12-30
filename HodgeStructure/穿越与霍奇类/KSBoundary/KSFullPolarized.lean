import KSFullAmbiguity
import KSFullCoreSpin

namespace KSShear
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

def Z (t : K) : A K := !![0,0,-t,1; 0,0,-1,0; 0,-1,0,0; 1,-t,0,0]

def threeAxis (t : K) : Fin 3 → A K := ![X K,Y t,Z t]

theorem zSquare (t : K) : Z t * Z t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z,Matrix.mul_apply,Fin.sum_univ_four]

theorem antiXZ (t : K) : X K * Z t = -(Z t * X K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X,Z,Matrix.mul_apply,Fin.sum_univ_four]

theorem antiYZ (t : K) : Y t * Z t = -(Z t * Y t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Y,Z,Matrix.mul_apply,Fin.sum_univ_four]

theorem zCompat (t : K) : (Z t * C K)ᵀ = -(Z t * C K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z,C]

theorem triAnti (t : K) (i j : Fin 3) (h : i ≠ j) :
    threeAxis t i * threeAxis t j = -(threeAxis t j * threeAxis t i) := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact antiXY t
  · exact antiXZ t
  · exact reverseNeg (antiXY t)
  · exact (h rfl).elim
  · exact antiYZ t
  · exact reverseNeg (antiXZ t)
  · exact reverseNeg (antiYZ t)
  · exact (h rfl).elim

def triple (t : K) : KSClifford.System K (Fin 3) (Fin 4) where
  χ := C K
  dual := -C K
  inverse := by rw [mul_neg,(validC K).2,neg_neg]
  inverse' := by rw [neg_mul,(validC K).2,neg_neg]
  skew := (validC K).1
  E := threeAxis t
  ν _ := 1
  nz _ := one_ne_zero
  sq i := by
    rw [one_smul]
    fin_cases i
    · exact squares t 0
    · exact squares t 1
    · exact zSquare t
  anti := triAnti t
  compat i := by
    fin_cases i
    · exact compatible t 0
    · exact compatible t 1
    · exact zCompat t

def zForm (r s : K) : A K :=
  -exterior (a K) (c K) - exterior (b K) (d K) -
      r • exterior (a K) (d K) + s • exterior (b K) (c K)

theorem upperZ (t : K) : Z t * C K = zForm t 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z,C,zForm,a,b,c,d,exterior,Matrix.mul_apply,Fin.sum_univ_four]

theorem lowerZ (t : K) : C K * Z t = zForm 0 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z,C,zForm,a,b,c,d,exterior,Matrix.mul_apply,Fin.sum_univ_four]

set_option maxHeartbeats 1700000

theorem zUpper (t : K) : sq4 (Z t * C K) = sq4 (Z (0:K) * C K) := by
  rw [upperZ,upperZ]
  funext i j k l
  simp only [sq4,zForm,Matrix.sub_apply,Matrix.neg_apply,Matrix.add_apply,Matrix.smul_apply,
    exterior,Matrix.of_apply,smul_eq_mul,zero_mul,sub_zero,add_zero]
  ring

theorem zLower (t : K) : sq4 (C K * Z t) = sq4 (C K * Z (0:K)) := by
  rw [lowerZ,lowerZ]
  funext i j k l
  simp only [sq4,zForm,Matrix.sub_apply,Matrix.neg_apply,Matrix.add_apply,Matrix.smul_apply,
    exterior,Matrix.of_apply,smul_eq_mul,zero_mul,sub_zero]
  ring

theorem tripleOm (t : K) (i j k l : Fin 4) :
    (triple t).omega i j k l = sq4 (X K * C K) i j k l + sq4 (Y t * C K) i j k l +
      sq4 (Z t * C K) i j k l := by
  rw [KSClifford.System.omega,Fin.sum_univ_three]
  simp [triple,KSClifford.System.P,threeAxis]

theorem tripleConstant (t : K) : (triple t).omega = (triple (0:K)).omega := by
  funext i j k l
  rw [tripleOm,tripleOm,cup_upper,zUpper]

def J (t : K) := Y t * Z t

def polar (K : Type*) [Field K] := X K * C K

theorem jSquare (t : K) : J t * J t = -1 := by
  have yy : Y t * Y t = 1 := squares t 1
  rw [J,Matrix.mul_assoc,← Matrix.mul_assoc (Z t),reverseNeg (antiYZ t),
    neg_mul,Matrix.mul_assoc (Y t),zSquare,mul_one,mul_neg,yy]

theorem positiveMatrix (t : K) :
    J t * polar K = !![1+t^2,t,0,0; t,1,0,0; 0,0,1,0; 0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J,Y,Z,polar,X,C,Matrix.mul_apply,Fin.sum_univ_four]
  ring

theorem metricEval (t : K) (v : Fin 4 → K) :
    v ⬝ᵥ ((J t * polar K) *ᵥ v) =
       v 0 ^ 2 + (t * v 0 + v 1) ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [positiveMatrix]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem isPositive [LinearOrder K] [IsStrictOrderedRing K]
    (t : K) (v : Fin 4 → K) (hv : v ≠ 0) :
    0 < v ⬝ᵥ ((J t * polar K) *ᵥ v) := by
  rw [metricEval]
  have h₀ := sq_nonneg (v 0)
  have h₁ := sq_nonneg (t*v 0 + v 1)
  have h₂ := sq_nonneg (v 2)
  have h₃ := sq_nonneg (v 3)
  by_contra! h
  have a : v 0 = 0 := by nlinarith
  have b : v 1 = 0 := by rw [a,mul_zero,zero_add] at h; nlinarith
  have c : v 2 = 0 := by nlinarith
  have d : v 3 = 0 := by nlinarith
  apply hv
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

end
end KSShear
