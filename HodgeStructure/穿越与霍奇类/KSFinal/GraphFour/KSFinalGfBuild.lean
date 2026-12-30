import KSFinalGfSelect
import KSFinalCuNet

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

variable {I J T K : Type*} {P : J → Type*}
    [DecidableEq I] [Fintype J] [Fintype K] [∀ j, Fintype (P j)]

variable (color : ∀ j, P j → I)

theorem sum_cost (z : K → ∀ j, P j → ℤ) :
    cost color (∑ k, z k) ≤ ∑ k, cost color (z k) := by
  classical
  suffices ∀ s : Finset K, cost color (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cost color (z k) from
    this univ
  intro s
  induction s using Finset.induction with
  | empty => intro i; simp [cost]
  | @insert k s n ih =>
    rw [sum_insert n,sum_insert n]
    exact (subadd _ _ _).trans (add_le_add le_rfl ih)

omit [DecidableEq I] in
theorem sum_value (d : ∀ j, P j → ℤ) (z : K → ∀ j, P j → ℤ) :
    value d (∑ k, z k) = ∑ k, value d (z k) := by
  classical
  suffices ∀ s : Finset K, value d (∑ k ∈ s, z k) = ∑ k ∈ s, value d (z k) from
    this univ
  intro s
  induction s using Finset.induction with
  | empty => simp [value]
  | @insert k s n ih => rw [sum_insert n,sum_insert n,value_add,ih]

variable (task : J → T) (want : K → T)

theorem assemble [∀ j, Nonempty (P j)] {b : I → ℕ}
    (r : Reserve task want color b) : Possible task want color b := by
  classical
  obtain ⟨f,e,h⟩ := r
  refine ⟨∑ k, buy P (f k),?_,?_⟩
  · exact (sum_cost color _).trans (by simpa only [cost_buy] using h)
  intro u
  change 2 ∣ value (jump task u) (∑ k, buy P (f k)) - _
  rw [sum_value]
  simp only [value_buy,across,e,sub_self,dvd_zero]

theorem possible_iff [∀ j, Nonempty (P j)] (w : Function.Injective want) (b : I → ℕ) :
    Possible task want color b ↔ Reserve task want color b :=
  ⟨choose_rows task want color w,assemble color task want⟩

end GraphFour
end KSFinal
