import KSFinalHwPaths
import Mathlib.Order.WellQuasiOrder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Module

namespace KSFinal
namespace HodgeWidth

variable {ι : Type*} {S : Set (Vec ι)} [Fintype S]

def count (m : S → ℕ) := ∑ s, m s
def resultant (m : S → ℕ) : Vec ι := ∑ s, m s • s.val

theorem count_plus (a b : S → ℕ) : count (a+b) = count a + count b := by
  simp [count,Finset.sum_add_distrib]

theorem resultant_plus (a b : S → ℕ) :
    resultant (a+b) = resultant a + resultant b := by
  simp [resultant,add_smul,Finset.sum_add_distrib]

theorem Word.counts {n : ℕ} {x : Vec ι} (w : Word S n x) :
    ∃ m : S → ℕ, count m = n ∧ resultant m = x := by
  classical
  induction w with
  | nil => exact ⟨0,by simp [count],by simp [resultant]⟩
  | @step n x s h _ ih =>
    obtain ⟨m,hn,hx⟩ := ih
    let e : S → ℕ := fun a => if a = ⟨s,h⟩ then 1 else 0
    have a : count e = 1 := by simp [count,e]
    have b : resultant e = s := by simp [resultant,e,ite_smul]
    refine ⟨e+m,?_,?_⟩
    · rw [count_plus,hn,a,add_comm]
    rw [resultant_plus,b,hx]

theorem words_from_counts (m : S → ℕ) :
    Word S (count m) (resultant m) := by
  classical
  suffices ∀ t : Finset S, Word S (∑ s ∈ t, m s) (∑ s ∈ t, m s • s.val) from
    this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Word.nil (S := S))
  | @insert s t h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    simpa using ((single s.property).repeat (m s)).plus ih

theorem subtract_counts {a b : S → ℕ} (h : a ≤ b) :
    Word S (count b - count a) (resultant b - resultant a) := by
  have e : (b-a)+a = b := by funext i; exact Nat.sub_add_cancel (h i)
  have x := congrArg count e
  have y := congrArg resultant e
  rw [count_plus] at x
  rw [resultant_plus] at y
  rw [← x,← y,Nat.add_sub_cancel,add_sub_cancel_right]
  exact words_from_counts (b-a)

end HodgeWidth
end KSFinal
