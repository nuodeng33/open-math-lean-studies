import ObCut

namespace FullRows
open Finset


variable {T X : Type} [Fintype T] [DecidableEq T]
  {read : X → T → ℤ} {pay : X → ℤ} {R : ℤ} {x y : X}

def mark (x y : X) (u i : T) := if u=i then x else y

theorem marked (u : T) (h : ∀ t, read x t = 1 + read y t)
    (hs : ∑ t, read y t = -1)
    (hc : pay x = R-1) (hd : pay y = 1) :
    clear (fun i t => read (mark x y u i) t) ∧
      (∀ j, u≠j → mark x y u u ≠ mark x y u j) ∧
      ∑ i, pay (mark x y u i) = R + Fintype.card T - 2 := by
  refine ⟨fun σ => ?_,fun j hj => ?_,?_⟩
  · have e (i : T) : read (mark x y u i) (σ i) =
        (if u=i then (1:ℤ) else 0) + read y (σ i) := by
      by_cases ht : u=i <;> simp [mark,ht,h]
    simp only [e,sum_add_distrib,Fintype.sum_ite_eq]
    rw [Equiv.sum_comp σ (read y),hs]
    decide
  · have ne : x ≠ y := by
      intro e
      have := h u
      rw [e] at this
      omega
    simpa [mark,hj] using ne
  · have e (i : T) : pay (mark x y u i) =
        (if u=i then R-2 else 0) + 1 := by
      by_cases ht : u=i <;> simp [mark,ht,hc,hd]
      omega
    simp only [e,sum_add_distrib,Fintype.sum_ite_eq,sum_const,card_univ,nsmul_eq_mul]
    ring

end FullRows
