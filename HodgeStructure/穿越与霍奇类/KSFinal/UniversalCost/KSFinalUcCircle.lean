import KSFinalUcComplete
import Mathlib.Algebra.Group.Fin.Basic

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

def ringTable (A : Finset (Tag r)) (i j : Tag r) : ℕ :=
  if i+j∈A then 1 else 0

theorem ring_sum (A : Finset (Tag r)) (i : Tag r) : total (ringTable A i)=A.card := by
  calc
    _ = ∑ j : Tag r,(if j∈A then 1 else 0 : ℕ) :=
      Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
    _ = _ := (Finset.card_eq_sum_ite (Finset.subset_univ A)).symm

theorem ring_zero (A : Finset (Tag r)) (ha : A.card<r+2) (i : Tag r) :
    ∃ j,ringTable A i j=0 := by
  by_contra! hn
  have he (j) : ringTable A i j=1 := by
    by_cases h : i+j∈A
    · exact ite_eq_left h
    exact (hn j (ite_eq_right h)).elim
  have hc := ring_sum A i
  simp only [total,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    mul_one] at hc
  omega

theorem ring_col (A : Finset (Tag r)) (j : Tag r) :
    ∑ i,(ringTable A i j:ℝ)=A.card := by
  have he (i) : ringTable A i j=ringTable A j i := by simp only [ringTable,add_comm i j]
  simp only [he,← Nat.cast_sum]
  exact congrArg (fun n:ℕ => (n:ℝ)) (ring_sum A j)

def evenMix (r : ℕ) : Mix r :=
  ⟨fun _ => 1/((r:ℝ)+2),fun _ => by positivity,by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rw [mul_one_div,div_self (by positivity)]⟩

theorem even_loss (A : Finset (Tag r)) (i : Tag r) :
    loss (evenMix r) (ringTable A i)=(A.card:ℝ)/(r+2) := by
  rw [loss]
  change (∑ j,(1/((r:ℝ)+2))*(ringTable A i j:ℝ))=_
  rw [← Finset.mul_sum,← Nat.cast_sum,show (∑ j,ringTable A i j)=A.card from ring_sum A i]
  ring

theorem average (A : Finset (Tag r)) (d : Mix r) :
    (∑ i,loss d (ringTable A i))=(A.card:ℝ) := by
  simp only [loss]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,ring_col,← Finset.sum_mul,d.property.2,one_mul]

end UniversalCost
end
end KSFinal
