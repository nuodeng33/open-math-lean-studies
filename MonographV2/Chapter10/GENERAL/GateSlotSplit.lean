import SlotSplit
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

theorem splitRest_finrank {m n:ℕ} (f:Fin n→FreeIndex m) (hf:Function.Injective f) :
    Module.finrank ℝ (SplitRest f)+n=Module.finrank ℝ (ChartAmbient m) := by
  classical
  have hc := Fintype.card_congr (Equiv.ofInjective f hf)
  have he := Fintype.card_congr (Equiv.Set.sumCompl (Set.range f))
  rw [Fintype.card_sum] at he
  simp only [Fintype.card_fin] at hc
  have he' : Fintype.card (Set.range f)+Fintype.card {k : FreeIndex m // k∉Set.range f}=Fintype.card (FreeIndex m) := he
  have hc' : n=Fintype.card (Set.range f) := hc
  simp only [SplitRest,ChartAmbient,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  omega

/-- Order is s,t, D4(X²),D4(X); the last two undergo F/G translations. -/
def fourthSlots (m:ℕ) (hm:4≤m) (k:Fin 4) : FreeIndex m :=
  freeSlot m (if k.val<2 then 5 else 7) (if k.val%2=0 then 2 else 1)
    (by split <;> omega) (by split <;> omega)
    (by intro h; revert h; fin_cases k <;> norm_num)

theorem fourthSlots_injective (m:ℕ) (hm:4≤m) : Function.Injective (fourthSlots m hm) := by
  intro i j h
  have hr := congrArg (fun k:FreeIndex m=>k.val.val/(m+2)) h
  have hc := congrArg (fun k:FreeIndex m=>k.val.val%(m+2)) h
  unfold fourthSlots at hr hc
  rw [freeSlot_row,freeSlot_row] at hr
  rw [freeSlot_col,freeSlot_col] at hc
  fin_cases i <;> fin_cases j <;> norm_num at *

/-- Ordered top/X²/X coordinates of D_(i-1), and the same three lower
coordinates of D_i, for every gate i≥5. -/
def higherSlots (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (k:Fin 6) : FreeIndex m :=
  freeSlot m (if k.val<3 then 2*(i-2)+1 else 2*(i-1)+1)
    (if k.val%3=0 then i-2 else if k.val%3=1 then 2 else 1)
    (by split <;> omega)
    (by split <;> (try split) <;> omega)
    (by intro h; revert h; fin_cases k <;> norm_num <;> omega)

theorem higherSlots_injective (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) :
    Function.Injective (higherSlots m i hi hm) := by
  intro a b h
  have hr := congrArg (fun k:FreeIndex m=>k.val.val/(m+2)) h
  have hc := congrArg (fun k:FreeIndex m=>k.val.val%(m+2)) h
  unfold higherSlots at hr hc
  rw [freeSlot_row,freeSlot_row] at hr
  rw [freeSlot_col,freeSlot_col] at hc
  fin_cases a <;> fin_cases b <;> norm_num at * <;> omega

end
end MF01.General
