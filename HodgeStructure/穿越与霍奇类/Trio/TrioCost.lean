import GlyphPair
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

def tripleM : Fin 3 → ℤ := ![2,3,4]

theorem threeGap (t : Fin 3 → ℤ) :
    dot (gap tripleM) t = 0 ↔ 3*t 0 + 5*t 1 + 7*t 2 = 0 := by
  unfold dot
  rw [Fin.sum_univ_three]
  change 6*t 0 + 10*t 1 + 14*t 2 = 0 ↔ _
  omega

theorem threeCost (t : Fin 3 → ℤ) :
    cost (slots tripleM) t = 22*|t 0| + 34*|t 1| + 46*|t 2| := by
  unfold cost
  rw [Fin.sum_univ_three]
  rfl

theorem threeNonzero {t : Fin 3 → ℤ} (ht : t ≠ 0) :
    t 0 ≠ 0 ∨ t 1 ≠ 0 ∨ t 2 ≠ 0 := by
  by_contra! h
  apply ht
  funext i
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem threeBounds (a b c : ℤ) (he : 3*a+5*b+7*c = 0)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h : 22*|a| + 34*|b| + 46*|c| < 212) :
    (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∧
    (136 ≤ 22*|a| + 34*|b| + 46*|c|) ∧
    (22*|a| + 34*|b| + 46*|c| ≤ 136 →
      (a=1 ∧ b= -2 ∧ c=1) ∨ (a= -1 ∧ b=2 ∧ c= -1)) := by
  have ha := le_abs_self a
  have ha' := neg_le_abs a
  have hb := le_abs_self b
  have hb' := neg_le_abs b
  have hc := le_abs_self c
  have hc' := neg_le_abs c
  have hx : a ≠ 0 := by
    intro ha0
    by_cases hk : -2*b-3*c = 0 <;> omega
  have hy : b ≠ 0 := by
    intro hb0
    by_cases hk : a+2*c = 0 <;> omega
  have hz : c ≠ 0 := by
    intro hc0
    by_cases hk : -a-2*b = 0 <;> omega
  refine ⟨⟨hx,hy,hz⟩,?_⟩
  by_cases hu : a+b+c = 0
  · have he' : a=c ∧ b= -2*a := by omega
    omega
  · have hs : 2 ≤ a+b+c ∨ a+b+c ≤ -2 := by
      by_cases hr : a+2*b+3*c = 0 <;> omega
    have hl : 5 ≤ |a|+|b|+|c| := by omega
    have hd : 136 < 22*|a| + 34*|b| + 46*|c| := by omega
    exact ⟨hd.le,fun h' => False.elim (hd.not_ge h')⟩

end
end FiniteHodge
