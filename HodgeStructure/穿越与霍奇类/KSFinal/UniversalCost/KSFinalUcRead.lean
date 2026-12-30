import KSFinalUcLoad

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

variable {L : ℕ} {v : Tag r→ℕ}

theorem charged (h : Team r W) (hv : total v≤L) (d : Mix r) :
    quote (weighted d) (target W L v)=(price r L:ℝ)-loss d v := by
  rw [projection,weighted_anchor,mul_one,Nat.cast_sub hv]
  have h1 : (∑ i,quote (weighted d) (W i))=((r+1:ℕ):ℝ) := by
    simp only [weighted_entry h,Finset.sum_sub_distrib,d.property.2,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    push_cast
    ring
  have h2 : (∑ i,(v i:ℝ)*quote (weighted d) (W i))=(total v:ℝ)-loss d v := by
    rw [total,Nat.cast_sum,loss,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [weighted_entry h]
    ring
  rw [h1,h2,price]
  push_cast
  ring

theorem attain (h : Team r W) (hv : total v≤L) {j : Tag r} (hj : v j=0) :
    Best (r+2) (target W L v) (price r L) := by
  refine ⟨loaded h hv,?_⟩
  intro m hm
  have he := allowed (weighted (pointMass j)) hm
  rw [charged h hv,loss_single,hj,Nat.cast_zero,sub_zero] at he
  exact_mod_cast he

theorem no_loss {d : Mix r} (v : Tag r→ℕ) (he : loss d v≤0)
    {j : Tag r} (hj : 0<d.val j) : v j=0 := by
  have hm := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => d.val i*(v i:ℝ))
    (fun i _ => mul_nonneg (d.property.1 i) (Nat.cast_nonneg _)) (Finset.mem_univ j)
  by_contra hn
  exact (not_le.mpr (mul_pos hj (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))))
    (hm.trans he)

theorem some_column (d : Mix r) : ∃ j, 0<d.val j := by
  by_contra! h
  have he := Finset.sum_nonpos (s:=Finset.univ) (f:=d.val) fun i _ => h i
  rw [d.property.2] at he
  exact not_le.mpr zero_lt_one he

theorem active (h : Team r W) (hv : total v≤L) (ε : ℝ) (d : Mix r) :
    close (weighted d) ε (target W L v) (price r L) ↔ loss d v≤ε := by
  rw [close,charged h hv]
  constructor <;> intro he <;> linarith

theorem discounted (h : Team r W) (hv : total v≤L) {ε : ℝ} (p : Price (r+2))
    (he : close p ε (target W L v) (price r L)) : loss (normalized h p) v≤ε := by
  apply (active h hv ε _).mp
  exact le_trans he (add_le_add (envelope h p v L) le_rfl)

end UniversalCost
end
end KSFinal
