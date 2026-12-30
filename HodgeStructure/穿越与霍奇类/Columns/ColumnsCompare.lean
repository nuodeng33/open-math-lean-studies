import ColumnsMatrix

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

variable {s : Finset R} {Cs : List (Col R)}

theorem linear (C : Col R) (s : Finset R) (u : List ℕ) :
    p (C.n::u) s.card =
      ∑ x, (p u s.card + (hit C s x:ℤ)*(p u (s.card-1)-p u s.card)) := by
  rw [p,sum_add_distrib,← sum_mul,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem pessimistic (g : valid m (Cs.map Col.n)) (h : s.card ≤ m) :
    p (Cs.map Col.n) s.card ≤ count Cs s := by
  induction Cs generalizing s with
  | nil => simp [count,p]
  | cons C Cs ih =>
    rw [count,List.map_cons,linear]
    have u := (intro_head g).2
    apply sum_le_sum
    intro x _
    have w := partition C s x
    have e := secant u h (by omega : hit C s x ≤ s.card)
    rw [show s.card-hit C s x=(rest C s x).card by omega] at e
    exact e.trans (ih u (by omega))

theorem ideal (h : ∀ c ∈ Cs, Function.Injective c.put) (s : Finset R) :
    p (Cs.map Col.n) s.card = count Cs s := by
  induction Cs generalizing s with
  | nil => simp [count,p]
  | cons C Cs ih =>
    rw [count,List.map_cons,linear]
    apply sum_congr rfl
    intro x _
    have w := partition C s x
    rw [tight (distinct s x (h C List.mem_cons_self)),
      show s.card-hit C s x=(rest C s x).card by omega]
    exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) _

end Columns
