import LedgerDirect
import Mathlib.Data.Fintype.Order

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]

variable {f : I → C} {d : I → ℤ}

theorem rowScale (f : I → C) (d : I → ℤ) (x : C) (H : ℤ) (v : I → ℤ) :
    charge (fun i => productData f H d (x,i)) v =
      H^(position x) * charge (fun i => H^(topSpot C-position (f i))*d i) v := by
  unfold charge
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [productData,place,off,pow_add,mul_assoc]

theorem indistinguishable (f : I → C) (d : I → ℤ) (H : ℤ) (hh : H ≠ 0)
    (x y : C) (v : I → ℤ) :
    charge (fun i => productData f H d (x,i)) v = 0 ↔
      charge (fun i => productData f H d (y,i)) v = 0 := by
  rw [rowScale,rowScale,mul_eq_zero,mul_eq_zero,
      or_iff_right (pow_ne_zero (position x) hh),or_iff_right (pow_ne_zero (position y) hh)]

variable [DecidableEq C]

omit [Fintype C] in
theorem scaleCharge {q : ℤ} (hq : q ≠ 0) (s : Set C) (L : ℤ) :
    cross f (fun i => q*d i) s L ↔ cross f d s L := by
  have hv (v : I → ℤ) : charge (fun i => q*d i) v = q * charge d v := by
    simp only [charge,mul_assoc,mul_sum]
  have hw (v : I → ℤ) (x : C) : sector f (fun i => q*d i) v x = q * sector f d v x := by
    simp only [sector,mul_sum,mul_ite,mul_zero,mul_assoc]
  unfold cross
  simp only [hv,hw,mul_eq_zero,or_iff_right hq,ne_eq]

theorem commonList (f : I → C) {K : ℤ} (hk : 0 ≤ K) (hd : ∀ i, 0 < d i) :
    ∃ w : C × I → ℤ, (∀ p, 0 < w p ∧ 4 ∣ w p) ∧
       (∀ x y : C, ∀ v : I → ℤ, charge (fun i => w (x,i)) v = 0 ↔
           charge (fun i => w (y,i)) v = 0) ∧
       ∀ (s : Set C) (L : ℤ), L ≤ K →
         (cross Prod.fst w s L ↔ cross f d s L) := by
  let a (i : I) := 4*d i
  obtain ⟨B,hb⟩ := Finite.exists_le (fun i => |a i|)
  let H := max B 0 * K + 1
  have hp : 0 ≤ max B 0 := le_max_right _ _
  have hh : 0 < H := by unfold H; nlinarith
  refine ⟨productData f H a,?_,indistinguishable _ _ _ hh.ne',?_⟩
  · intro p
    have ha : 0 < a p.2 := by unfold a; linarith [hd p.2]
    exact ⟨mul_pos (pow_pos hh _) ha,dvd_mul_of_dvd_right (dvd_mul_right 4 _) _⟩
  · intro s L hl
    apply Iff.trans _ (scaleCharge (q:=4) (by decide) s L)
    exact ⟨pull (fun i => (hb i).trans (le_max_left _ _)) hp
      (show max B 0*K < H by unfold H; omega) hl,put hh.ne'⟩

end
end ParallelTrace
