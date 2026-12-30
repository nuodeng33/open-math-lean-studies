import KSFinalUcColumn

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

def weighted (d : Mix r) : Price (r+2) :=
  ⟨fun U => ∑ j,d.val j*quote (label j) U,
    fun _ _ => by simp only [map_add,mul_add,Finset.sum_add_distrib],
    fun U n h => by
      change (∑ j,d.val j*quote (label j) U)≤(n:ℝ)
      calc
        _ ≤ ∑ j,d.val j*(n:ℝ) := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (allowed (label j) h) (d.property.1 j)
        _ = _ := by rw [← Finset.sum_mul,d.property.2,one_mul]⟩

theorem weighted_entry (h : Team r W) (d : Mix r) (i : Tag r) :
    quote (weighted d) (W i)=1-d.val i := by
  change (∑ j,d.val j*quote (label j) (W i))=_
  have he (j : Tag r) :
      d.val j*quote (label j) (W i)=d.val j-(if i=j then d.val j else 0) := by
    rw [label_entry h]
    split <;> simp
  simp only [he,Finset.sum_sub_distrib,d.property.2,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem weighted_anchor (d : Mix r) : quote (weighted d) (anchor r)=1 := by
  change (∑ j,d.val j*quote (label j) (anchor r))=_
  simp only [label_anchor,mul_one,d.property.2]

def shortfall (W : Tag r→Word) (p : Price (r+2)) (i : Tag r) := 1-quote p (W i)

theorem shortfall_nonneg (h : Team r W) (p : Price (r+2)) (i : Tag r) :
    0≤shortfall W p i := by
  have he := allowed p (h.one i)
  rw [Nat.cast_one] at he
  exact sub_nonneg.mpr he

theorem shortfall_one (h : Team r W) (p : Price (r+2)) :
    1≤∑ i,shortfall W p i := by
  have he := allowed p h.compact
  simp only [shortfall,Finset.sum_sub_distrib,← map_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  push_cast at *
  linarith

def normalized (h : Team r W) (p : Price (r+2)) : Mix r :=
  let D := ∑ i,shortfall W p i
  have hd : 0<D := zero_lt_one.trans_le (shortfall_one h p)
  ⟨fun i => shortfall W p i / D,
    fun i => div_nonneg (shortfall_nonneg h p i) hd.le,
    by simp only [div_eq_mul_inv,← Finset.sum_mul];exact mul_inv_cancel₀ hd.ne'⟩

theorem dominates (h : Team r W) (p : Price (r+2)) (i : Tag r) :
    quote p (W i)≤quote (weighted (normalized h p)) (W i) := by
  rw [weighted_entry h]
  have hm : (normalized h p).val i ≤ shortfall W p i :=
    div_le_self (shortfall_nonneg h p i) (shortfall_one h p)
  unfold shortfall at hm
  linarith

end UniversalCost
end
end KSFinal
