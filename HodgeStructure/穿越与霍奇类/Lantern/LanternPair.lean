import LanternPotential

namespace Lantern

variable {p : ℕ} {G : Type*} [AddCommGroup G]
variable {T : Fin (width p) → G} {q : ℕ → G}

def mate (p : ℕ) := vertex p (p-1) (p-1)

theorem regular_pair (hp : rangeP p) :
    legal p (p-1) (p-1) = true ∧
    (List.range (width p)).all (fun i => (vertex p 1 1).testBit i != (mate p).testBit i) = true := by
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem pair_total (hp : rangeP p) (T : Fin (width p) → G) :
    total p T (vertex p 1 1) + total p T (mate p) = ∑ i, T i := by
  unfold total
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have z := List.all_eq_true.mp (regular_pair hp).2 i.val (List.mem_range.mpr i.isLt)
  cases a : (vertex p 1 1).testBit i.val <;> cases b : (mate p).testBit i.val <;>
    simp_all only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]

theorem pair (hp : rangeP p) (h : action p T q)
    (hdual : q (vertex p 1 1) + q (mate p) = 0) :
    origin p T q + origin p T q + ∑ i, T i = 0 := by
  have e := formula hp h
  have u : q (mate p) = origin p T q + total p T (mate p) :=
    centers e (orbit hp (propagate h) (sub_add_cancel _ _).symm).2 _ _ (regular_pair hp).1
  have r : q (vertex p 1 1) = origin p T q + total p T (vertex p 1 1) :=
    (sub_add_cancel _ _).symm
  rw [←pair_total hp T,add_add_add_comm,←r,←u]
  exact hdual

end Lantern
