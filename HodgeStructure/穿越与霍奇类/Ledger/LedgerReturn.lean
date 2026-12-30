import LedgerBasis

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]
variable [DecidableEq C] {f : I → C} {d : I → ℤ} {t : C × I → ℤ}

theorem row (H : ℤ) (f : I → C) (d : I → ℤ) (t : C × I → ℤ) (x : C) :
    sector Prod.fst (productData f H d) t x =
      ∑ y, H^(off x y) * (∑ i, if f i = y then feed d t (x,i) else 0) := by
  unfold sector
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun y i =>
    H ^ off x y * if f i = y then feed d t (x,i) else 0)]
  apply sum_congr rfl
  intro i _
  simp [productData,place,feed,mul_ite,mul_assoc]

theorem readSector (h : ∀ n, coefficient (place f) (feed d t) n = 0)
    (H : ℤ) (x : C) :
    sector Prod.fst (productData f H d) t x =
      H^(topSpot C) * sector f d (takeDiag f t) x := by
  rw [row, sum_eq_single x]
  · rw [on_axis]
    congr 1
    unfold sector
    apply sum_congr rfl
    intro i _
    by_cases hi : f i = x
    · simp [takeDiag,feed,hi]
    · simp [hi]
  · intro y _ hy
    rw [← oneCell f (feed d t) hy.symm, h,mul_zero]
  · simp

theorem pull {s : Set C} {L K H B : ℤ} (hb : ∀ i, |d i| ≤ B)
    (hp : 0 ≤ B) (hh : B*K < H) (hl : L ≤ K)
    (hc : cross Prod.fst (productData f H d) s L) :
    cross f d s L := by
  obtain ⟨t,ht,hu,hz,x,hx⟩ := hc
  have h := allTests hb hp hh (hu.trans hl) hz
  rw [readSector h] at hx
  exact ⟨takeDiag f t,fun i hi => ht (f i,i) hi,(diagCost f t).trans hu,diagonal h,
    x,fun he => hx (by rw [he,mul_zero])⟩

end
end ParallelTrace
