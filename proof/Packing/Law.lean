module

public import Packing.Tail

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

namespace Scale

structure Law {ι : Type} [Fintype ι] (A : Finset ℕ) (m h t : ℕ) (x : ι → ℕ) : Prop where
  supported : ∀ i, x i ∈ A
  small : ∀ a, atom x a * m ≤ 32*(h:ℝ)
  diffuse : ∀ L : ℕ, budget h*t ≤ L → ∀ a, atom (samples x L) a * ((m:ℝ)^2*saving h t) ≤ 1

variable {m h t : ℕ} {A : Finset ℕ} {f : ℕ → Finset ℕ}

abbrev Outcomes (m h t : ℕ) := Label (count h t) (Fin (first m h)) (Fin (size m h t))

lemma steps_large (ph : 0 < h) (pt : 0 < t) : h ≤ steps h t := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ pt)
  unfold rate
  nlinarith

lemma atom_small (ph : 0 < h) (pt : 0 < t) (large : 2*steps h t ≤ m) :
    (1/((count h t:ℝ)*size m h t)+1/(first m h:ℝ))/2 * m ≤ 32*(h:ℝ) := by
  have large' : 2*h ≤ m := by have := steps_large ph pt;omega
  have left : m ≤ 32*h*(count h t*size m h t) := by
    refine (multiplicity _ large (steps_pos ph pt)).trans ?_
    unfold count steps rate size
    unfold steps rate
    nlinarith only [Nat.zero_le (h*t*(m/(16*h^2*t)))]
  have right : m ≤ 2*h*first m h := multiplicity _ large' ph
  have h₁ : (m:ℝ) ≤ 32*h*((count h t:ℝ)*size m h t) := by exact_mod_cast left
  have h₂ : (m:ℝ) ≤ 2*h*(first m h:ℝ) := by exact_mod_cast right
  have pos : 0 < m := by omega
  have ha : 0 < count h t*size m h t :=
    Nat.pos_of_ne_zero fun zero => by rw [zero,Nat.mul_zero] at left;omega
  have hp : 0 < (count h t:ℝ)*size m h t := by exact_mod_cast ha
  have fp : 0 < (first m h:ℝ) := by
    exact_mod_cast (Nat.div_pos (show h ≤ m by omega) ph)
  have s₁ := (div_le_iff₀ hp).mpr h₁
  have s₂ := (div_le_iff₀ fp).mpr h₂
  rw [div_mul_eq_mul_div,add_mul,one_div_mul_eq_div,one_div_mul_eq_div]
  linarith only [s₁,s₂,Nat.cast_nonneg (α := ℝ) h]

theorem law (ph : 0 < h) (pt : 0 < t) (large : 2*steps h t ≤ m) (cap : m ≤ 2^steps h t)
    (groups : Groups A (spacing h) (first m h) (size m h t) (count h t) f) :
    Nonempty (Outcomes m h t) ∧ ∃ x : Outcomes m h t → ℕ, Law A m h t x := by
  have wide : 2*h ≤ m := by have := steps_large ph pt;omega
  have hg : 0 < first m h := Nat.div_pos (by omega) ph
  have hs : 0 < size m h t := Nat.div_pos (by omega) (steps_pos ph pt)
  have hu := count_pos h pt
  obtain ⟨x,mem,small,bound⟩ := small_ball groups hg hs hu (cost_pos h) (gap h).le
  refine ⟨⟨((⟨0,hu⟩,⟨0,hg⟩,⟨0,hs⟩),false)⟩,x,mem,?_,?_⟩
  · intro a
    exact (mul_le_mul_of_nonneg_right (small a) (by positivity)).trans (atom_small ph pt large)
  intro L le a
  obtain ⟨fit,enough⟩ := depth le
  apply (mul_le_mul_of_nonneg_right (bound L fit a) (by positivity)).trans
  rw [add_mul]
  linarith only [error_small ph pt cap enough,main_small ph pt cap wide]

end Scale

end
end MultiplicationBudget.Packing
