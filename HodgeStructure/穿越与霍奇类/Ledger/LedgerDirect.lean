import LedgerReturn

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]
variable [DecidableEq C] {f : I → C} {d : I → ℤ} {t : C × I → ℤ}

def putDiag (f : I → C) (v : I → ℤ) (p : C × I) : ℤ :=
  if f p.2 = p.1 then v p.2 else 0

theorem sameCost (f : I → C) (v : I → ℤ) :
    lengthOf (putDiag f v) = lengthOf v := by
  unfold lengthOf
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (f i)]
  · simp [putDiag]
  · intro y _ hy
    simp [putDiag,hy.symm]
  · simp

theorem sameCharge (f : I → C) (v d : I → ℤ) (H : ℤ) :
    charge (productData f H d) (putDiag f v) = H^(topSpot C)*charge d v := by
  unfold charge
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (f i)]
  · simp [putDiag,productData,place,on_axis,mul_assoc]
  · intro y _ hy
    simp [putDiag,hy.symm]
  · simp

theorem sameSector (f : I → C) (v d : I → ℤ) (H : ℤ) (x : C) :
    sector Prod.fst (productData f H d) (putDiag f v) x = H^(topSpot C)*sector f d v x := by
  unfold sector
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : f i = x
  · simp [putDiag,productData,place,h,on_axis,mul_assoc]
  · simp [putDiag,productData,mul_ite,h]

theorem put {s : Set C} {L H : ℤ} (hh : H ≠ 0) (hc : cross f d s L) :
    cross Prod.fst (productData f H d) s L := by
  obtain ⟨v,hv,hl,hz,x,hx⟩ := hc
  refine ⟨putDiag f v,?_,by rw [sameCost];exact hl,by rw [sameCharge,hz,mul_zero],x,?_⟩
  · rintro ⟨y,i⟩ hy
    change y ∉ s at hy
    by_cases h : f i = y
    · simp [putDiag,h,hv i (by rwa [h])]
    · simp [putDiag,h]
  · rw [sameSector]
    exact mul_ne_zero (pow_ne_zero _ hh) hx

end
end ParallelTrace
