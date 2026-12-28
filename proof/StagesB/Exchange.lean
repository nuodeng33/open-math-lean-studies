module

public import StagesB.Short
public import Mathlib.Tactic.FinCases

/-! Exchanging the two first-order directions in the double-specialized chart
swaps only the two ordinary direction columns. The mixed column is fixed. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1100000

def srcSwap (i : Fin 31) : Fin 31 :=
  if i.val < 13 then i else if h : i.val < 21 then ⟨i.val+8,by omega⟩
    else if i.val < 29 then ⟨i.val-8,by omega⟩ else i

def dstSwap (j : Fin 31) : Fin 31 :=
  if h : j.val % 4 = 1 then ⟨j.val+1,by omega⟩
    else if j.val % 4 = 2 then ⟨j.val-1,by omega⟩ else j

lemma src_twice : ∀ i, srcSwap (srcSwap i) = i := by decide +kernel
lemma dst_twice : ∀ i, dstSwap (dstSwap i) = i := by decide +kernel

variable {R : Type} [CommRing R] (x : Labels R)

def exchange : Labels R := x ∘ srcSwap

lemma seventh_exchange : seventh (exchange x) = seventh x := by
  change x 29+x 13*x 23+x 21*x 15 - 2*x 13*x 21 = _
  rw [seventh]
  ring

lemma oct_exchange : oct4 (exchange x) = swap _ (oct4 x) := rfl

lemma twelve_exchange : twelve4 (exchange x) = swap _ (twelve4 x) := by
  rw [twelve4,seventh_exchange]
  rfl

lemma short_exchange : short (exchange x) = swap _ (short x) := by
  have hu : u4 (exchange x) = swap _ (u4 x) := rfl
  have hv : v4 (exchange x) = swap _ (v4 x) := rfl
  have hr : r4 (exchange x) = swap _ (r4 x) := rfl
  have ha : scalar (exchange x 5) = swap _ (scalar (x 5)) := rfl
  have hb : scalar (exchange x 10) = swap _ (scalar (x 10)) := rfl
  simp only [short,map_add,map_mul,oct_exchange,twelve_exchange,hu,hv,hr,ha,hb]

lemma swapped_column (q : D₂ R[X]) (j : Fin 31) :
    (atIndex (j.val%4) (swap _ q)).coeff (j.val/4) =
      (atIndex ((dstSwap j).val%4) q).coeff ((dstSwap j).val/4) := by
  fin_cases j <;> rfl

theorem H_exchange : H (exchange x) = H x ∘ dstSwap := by
  funext j
  rw [Function.comp_apply,compressed,compressed,short_exchange,swapped_column]

end
end MultiplicationBudget.StagesB
