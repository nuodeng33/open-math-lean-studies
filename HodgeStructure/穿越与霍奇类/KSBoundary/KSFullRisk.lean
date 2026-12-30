import KSFullCommon
namespace KSShear
open KSClifford KSFinal Finset
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

structure View (K : Type*) [Field K] where
  skew : A K
  dual : A K
  signs : Fin 4 → K
  normal : A K
  complex : A K
  metric : A K
  omega : Tensor K (Fin 4)
  packet : Tensor K (Fin 4)

def data (u v : K) (h : u^2+v^2=1) : View K :=
  ⟨C K,-C K,signature K,X K,J 0,polar K,
    (four u v h).omega,Forms.packet (fourFam u v h) (unitC K)⟩

theorem oneView (u v : K) (h : u^2 + v^2 = 1) :
    data u v h = data (1:K) 0 (by simp) := by
  unfold data
  rw [(dataFixed _ _ h).1,(dataFixed _ _ h).2]

def truth (u v : K) (h : u^2+v^2=1) (A₀ : A K) :=
  (fourFam u v h).proj (Forms.tr K (Fin 4)) A₀

def shared (M : A K) := (three (0:K)).proj (Forms.tr K (Fin 4)) M

def first (M : A K) := -((T 1 0 * M).trace) / 4
def second (M : A K) := -((T 0 1 * M).trace) / 4

def estimator (_ : View K) (M : A K) :=
    shared M + (2:K)⁻¹ • T (first M) (second M)

theorem tLinear (u v : K) : T u v = u • T 1 0 + v • T 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T]

theorem tScale (r u v : K) : r • T u v = T (r*u) (r*v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T]

theorem tSub (u v s t : K) : T u v - T s t = T (u-s) (v-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T] <;> ring

theorem truthFormula (u v : K) (h : u^2+v^2=1) (M : A K) :
    truth u v h M = shared M + (u*first M + v*second M) • T u v := by
  have k : Forms.tr K (Fin 4) (1:A K) = 4 := by
    change Matrix.trace (1:A K) = _
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [truth,shared,Family.proj_val,Family.proj_val,Fin.sum_univ_four,Fin.sum_univ_three]
  apply congrArg₂ (· + ·)
  · rfl
  · change ((-1 * Forms.tr K (Fin 4) 1)⁻¹ * (T u v * M).trace) • T u v = _
    rw [k,tLinear u v,add_mul,smul_mul_assoc,smul_mul_assoc,Matrix.trace_add,
       Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
    apply congrArg (fun z : K => z • (u • T (1:K) 0 + v • T 0 1))
    unfold first second
    rw [neg_one_mul,inv_neg]
    ring

def energy (M : A K) := ∑ i, ∑ j, M i j ^ 2

theorem energyT (u v : K) : energy (T u v) = 4 * (u^2 + v^2) := by
  simp [energy,T,Fin.sum_univ_four]
  ring

theorem energyDecomp [CharZero K] (M : A K) :
    energy (M - T (first M) (second M)) =
       energy M - 4*(first M ^ 2 + second M ^ 2) := by
  simp [energy,first,second,T,Matrix.trace,Fin.sum_univ_four,Matrix.vecMul,dotProduct]
  ring

theorem exactRisk [CharZero K] (u v : K) (h : u^2+v^2=1) (D : View K) (M : A K) :
    energy (truth u v h M - estimator D M) = first M ^ 2 + second M ^ 2 := by
  rw [truthFormula,estimator,add_sub_add_left_eq_sub,tScale,tScale,tSub,energyT]
  calc
    _ = first M ^ 2 + second M ^ 2 +
      4*(u^2+v^2-1)*(u*first M + v*second M)^2 := by ring
    _ = _ := by rw [h]; ring

theorem sharedZero (K : Type*) [Field K] : shared (T (1:K) 0) = 0 := by
  have h (i : Fin 3) : ((three (0:K)).E i * T 1 0).trace = 0 := by
    fin_cases i <;> simp [three,triple,threeAxis,T,X,Y,Z,Matrix.trace,Fin.sum_univ_four]
  rw [shared,Family.proj_val]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (_ * ((three (0:K)).E i * T 1 0).trace) • _ = _
  rw [h,mul_zero,zero_smul]

theorem opposite [CharZero K] :
    truth (1:K) 0 (by simp) (T 1 0) = T 1 0 ∧ truth (0:K) 1 (by simp) (T 1 0) = 0 := by
  have e : first (T (1:K) 0) = 1 := by
    norm_num [first,T,Matrix.trace,Fin.sum_univ_four]
  have f : second (T (1:K) 0) = 0 := by
    norm_num [second,T,Matrix.trace,Fin.sum_univ_four]
  simp [truthFormula,sharedZero,e,f]

end
end KSShear
