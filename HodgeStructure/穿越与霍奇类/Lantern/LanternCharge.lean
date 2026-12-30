import LanternPair
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Card

namespace Lantern

variable {p : ℕ} {G : Type*} [AddCommGroup G]
variable {T : Fin (width p) → G} {q : ℕ → G}
variable {J : Type*} [Fintype J]

def tally (v : J → ℕ) (i : ℕ) : ℤ := ∑ j, if (v j).testBit i then (1:ℤ) else 0

theorem collect (v : J → ℕ) (T : Fin (width p) → G) :
    (∑ j, total p T (v j)) = ∑ i, tally v i.val • T i := by
  unfold total tally
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem inventory (hp : rangeP p) (h : action p T q) (v : J → ℕ)
    (hv : ∀ j, (mask p).testBit (v j) = true) :
    (∑ j, q (v j)) =
    (Fintype.card J : ℤ) • origin p T q + ∑ i, tally v i.val • T i := by
  have H : ∀ j, q (v j) = origin p T q + total p T (v j) :=
    fun j => formula hp h _ (hv j)
  simp only [H,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,collect,
    Nat.cast_smul_eq_nsmul]

theorem balance (hp : rangeP p) (h : action p T q)
    (hdual : q (vertex p 1 1) + q (mate p) = 0)
    (v : J → ℕ) (hv : ∀ j, (mask p).testBit (v j) = true)
    (b : Fin (width p) → ℤ) (m : ℤ) (even : (Fintype.card J : ℤ)=m+m)
    (clear : ∀ i, tally v i.val + b i = m) :
    (∑ j, q (v j)) + ∑ i, b i • T i = 0 := by
  rw [inventory hp h v hv,even,add_smul,add_assoc,←Finset.sum_add_distrib]
  simp only [←add_smul,clear]
  rw [←Finset.smul_sum,add_smul,←smul_add,←smul_add,pair hp h hdual,smul_zero]

end Lantern
