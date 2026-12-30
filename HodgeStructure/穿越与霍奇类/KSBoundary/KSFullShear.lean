import KSFullObservable
import Mathlib.Tactic.FinCases

/-!
In dimension four the observables may have an entire affine
family of answers. The calculation uses elementary transvections.
-/
namespace KSShear
open KSClifford Finset
open scoped Matrix
noncomputable section

abbrev A (K : Type*) := Matrix (Fin 4) (Fin 4) K
variable (K : Type*) [Field K]

def C : A K := !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-1,0]

def X : A K := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]

variable {K}

def Y (t : K) : A K := !![0,0,1,t; 0,0,0,1; 1,-t,0,0; 0,1,0,0]

def letters (t : K) : Fin 2 → A K := ![X K,Y t]

theorem validC (K : Type*) [Field K] : (C K)ᵀ = -C K ∧ C K * C K = -1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [C,Matrix.mul_apply,Fin.sum_univ_four]

theorem squares (t : K) (i : Fin 2) : letters t i * letters t i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [letters,X,Y,Matrix.mul_apply,Fin.sum_univ_four]

theorem antiXY (t : K) : X K * Y t = -(Y t * X K) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [X,Y,Matrix.mul_apply,Fin.sum_univ_four]

theorem reverseNeg {x y : A K} (h : x = -y) : y = -x := by rw [h,neg_neg]

theorem anti (t : K) (i j : Fin 2) (h : i ≠ j) :
    letters t i * letters t j = -(letters t j * letters t i) := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact antiXY t
  · exact reverseNeg (antiXY t)
  · exact (h rfl).elim

theorem compatible (t : K) (i : Fin 2) :
    (letters t i * C K)ᵀ = -(letters t i * C K) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [letters,X,Y,C]

def system (t : K) : KSClifford.System K (Fin 2) (Fin 4) where
  χ := C K
  dual := -C K
  inverse := by rw [mul_neg,(validC K).2,neg_neg]
  inverse' := by rw [neg_mul,(validC K).2,neg_neg]
  skew := (validC K).1
  E := letters t
  ν _ := 1
  nz _ := one_ne_zero
  sq i := by rw [squares,one_smul]
  anti := anti t
  compat := compatible t

def exterior (u v : Fin 4 → K) : A K := Matrix.of fun i j => u i*v j - u j*v i

def a (K : Type*) [Field K] : Fin 4 → K := fun i => if i = 0 then 1 else 0
def b (K : Type*) [Field K] : Fin 4 → K := fun i => if i = 1 then 1 else 0
def c (K : Type*) [Field K] : Fin 4 → K := fun i => if i = 2 then 1 else 0
def d (K : Type*) [Field K] : Fin 4 → K := fun i => if i = 3 then 1 else 0

def skewForm (r s : K) : A K :=
  exterior (a K) (d K) - exterior (b K) (c K) -
      r • exterior (a K) (c K) - s • exterior (b K) (d K)

theorem upper (t : K) : Y t * C K = skewForm t 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Y,C,skewForm,a,b,c,d,exterior,Matrix.mul_apply,Fin.sum_univ_four]

theorem lower (t : K) : C K * Y t = skewForm 0 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Y,C,skewForm,a,b,c,d,exterior,Matrix.mul_apply,Fin.sum_univ_four]

set_option maxHeartbeats 1300000

theorem cup_upper (t : K) : sq4 (Y t * C K) = sq4 (Y (0:K) * C K) := by
  rw [upper,upper]
  funext i j k l
  simp only [sq4,skewForm,Matrix.sub_apply,Matrix.smul_apply,exterior,Matrix.of_apply,
    smul_eq_mul,zero_mul,sub_zero]
  ring

theorem cup_lower (t : K) : sq4 (C K * Y t) = sq4 (C K * Y (0:K)) := by
  rw [lower,lower]
  funext i j k l
  simp only [sq4,skewForm,Matrix.sub_apply,Matrix.smul_apply,exterior,Matrix.of_apply,
    smul_eq_mul,zero_mul,sub_zero]
  ring

theorem constant (t : K) : (system t).omega = (system (0:K)).omega := by
  funext i j k l
  rw [KSClifford.System.omega,KSClifford.System.omega,Fin.sum_univ_two,Fin.sum_univ_two]
  change (1:K)⁻¹ * sq4 (X K * C K) i j k l + (1:K)⁻¹ * sq4 (Y t * C K) i j k l =
     (1:K)⁻¹ * sq4 (X K * C K) i j k l + (1:K)⁻¹ * sq4 (Y (0:K) * C K) i j k l
  rw [cup_upper]

end
end KSShear
