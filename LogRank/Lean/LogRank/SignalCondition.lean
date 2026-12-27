module

public import LogRank.SignalEnergy

/-! Conditioning one positive prior on a nonempty subset changes
the relative entropy by the negative logarithm of its probability. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset
variable {X : Type} [Fintype X] [Nonempty X]
    {p : X → ℝ} {S : Finset X}

def weight (p : X → ℝ) (S : Finset X) := (∑ x ∈ S, p x)/(Fintype.card X:ℝ)

theorem weight_pos (hp : ∀ x, 0 < p x) (hs : S.Nonempty) : 0 < weight p S :=
  div_pos (sum_pos (fun i _ => hp i) hs) (by positivity)

open scoped Classical in
def onSet (p : X → ℝ) (S : Finset X) (x : X) :=
  if x ∈ S then p x / weight p S else 0

theorem condition_law (hp : ∀ x, 0 < p x) (hs : S.Nonempty) :
    Law (onSet p S) := by
  classical
  have hw := weight_pos hp hs
  refine ⟨fun x => ?_,?_⟩
  · rw [onSet]
    split
    · exact (div_pos (hp _) hw).le
    exact le_rfl
  simp only [onSet,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div]
  rw [div_eq_iff hw.ne',weight,mul_div_cancel₀ _ (by positivity)]

theorem condition_relative (hp : ∀ x, 0 < p x) (hs : S.Nonempty) :
    relative (onSet p S) p = -Real.log (weight p S) := by
  classical
  have hw := weight_pos hp hs
  have ht := (condition_law hp hs).total
  have he x : onSet p S x * Real.log (onSet p S x) -
      onSet p S x * Real.log (p x) = onSet p S x * -Real.log (weight p S) := by
    rw [onSet]
    split
    · rw [Real.log_div (hp x).ne' hw.ne']; ring
    simp
  rw [relative,div,avg,← sub_div,← sum_sub_distrib]
  simp only [he,← sum_mul,ht,mul_div_cancel_left₀ _ (by positivity : (Fintype.card X:ℝ) ≠ 0)]

end LogRank.Signal
