import KSFullFixed

namespace KSShear
open KSClifford KSFinal Finset
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

def tForm (u v : K) : A K :=
  u • (exterior (a K) (d K) + exterior (b K) (c K)) +
  v • (-exterior (a K) (c K) + exterior (b K) (d K))

theorem tUpper (u v : K) : T u v * C K = tForm u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
     simp [T,C,tForm,a,b,c,d,exterior,Matrix.mul_apply,Fin.sum_univ_four]

theorem tLower (u v : K) : C K * T u v = -(T u v * C K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [C,T,Matrix.mul_apply,Fin.sum_univ_four]

set_option maxHeartbeats 2200000

theorem wedgeCircle (u v : K) (i j k l : Fin 4) :
    sq4 (tForm u v) i j k l = (u^2 + v^2) * sq4 (tForm (1:K) 0) i j k l := by
  simp only [sq4,tForm,Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,
    smul_eq_mul,exterior,Matrix.of_apply]
  ring

theorem sqConstant (u v : K) (h : u^2 + v^2 = 1) :
    sq4 (T u v * C K) = sq4 (T (1:K) 0 * C K) := by
  funext i j k l
  rw [tUpper,tUpper,wedgeCircle u v,h,one_mul]

theorem sqNeg (B : A K) : sq4 (-B) = sq4 B := by
  funext i j k l
  simp [sq4]

theorem dualConstant (u v : K) (h : u^2 + v^2 = 1) :
    sq4 (C K * T u v) = sq4 (C K * T (1:K) 0) := by
  rw [tLower,tLower,sqNeg,sqNeg,sqConstant _ _ h]

theorem omFour (u v : K) (h : u^2 + v^2 = 1) (i j k l : Fin 4) :
    (four u v h).omega i j k l = (triple (0:K)).omega i j k l -
       sq4 (T u v * C K) i j k l := by
  rw [KSClifford.System.omega,Fin.sum_univ_four,tripleOm]
  simp [four,KSClifford.System.P,axes,signature,sub_eq_add_neg]

theorem packetFour (u v : K) (h : u^2 + v^2 = 1) (i j k l : Fin 4) :
    Forms.packet (fourFam u v h) (unitC K) i j k l =
     Forms.packet (three (0:K)) (unitC K) i j k l - sq4 (C K * T u v) i j k l := by
  rw [forms,Forms.packet,Fin.sum_univ_four]
  simp [unitC,fourFam,signature,axes,Forms.halfWedge,sq4,sub_eq_add_neg]

theorem dataFixed (u v : K) (h : u^2 + v^2 = 1) :
    (four u v h).omega = (four (1:K) 0 (by simp)).omega ∧
    Forms.packet (fourFam u v h) (unitC K) =
      Forms.packet (fourFam (1:K) 0 (by simp)) (unitC K) := by
  constructor
  · funext i j k l
    rw [omFour,omFour,sqConstant u v h]
  · funext i j k l
    rw [packetFour,packetFour,dualConstant u v h]

theorem fourAdjoint (u v : K) (h : u^2 + v^2 = 1) (i : Fin 4) :
    ((fourFam u v h).E i)ᵀ * (unitC K).val = (unitC K).val * (fourFam u v h).E i := by
  have e := ((four u v h).adjoint _).mp ((four u v h).goodE i)
  change ((fourFam u v h).E i)ᵀ * (-(unitC K).val) =
         (-(unitC K).val) * (fourFam u v h).E i at e
  rw [mul_neg,neg_mul,neg_inj] at e
  exact e

end
end KSShear
