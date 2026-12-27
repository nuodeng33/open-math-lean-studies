module

public import RankCompetition.NR01.ShadowSideOrder

/-!
# When a nonzero diagonal lies in a flat minor
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Minor

open Gon

variable {n : ℕ} [NeZero n] {a b i j : Fin n}

theorem next_row (hn : 3 ≤ n) (hab : a ≠ b) (hij : i ≠ j)
    (h : slack n a i * slack n b j = slack n b i * slack n a j)
    (ha : slack n a i ≠ 0) (hb : slack n b j ≠ 0) : b ≠ a+1 := by
  intro hf
  have hq := Cubic.equation ((root_inj n).ne hab.symm) (Cubic.slack_lines hij h)
  rw [hf,Cubic.step] at hq
  have he : (1 + spin n) * ((root i-spin n * root a) * (root j-spin n * root a)) = 0 := by
    linear_combination hq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Cubic.twist_ne hn)) with hi|hj
  · apply ha
    exact (Cubic.zero_at hn).mpr (.inr (root_inj n ((sub_eq_zero.mp hi).trans (Cubic.step a).symm)))
  apply hb
  exact (Cubic.zero_at hn).mpr
    (.inl ((root_inj n ((sub_eq_zero.mp hj).trans (Cubic.step a).symm)).trans hf.symm))

theorem necessary (hn : 3 ≤ n) (hc : Nat.Coprime 3 n) (hab : a ≠ b) (hij : i ≠ j)
    (h : slack n a i * slack n b j = slack n b i * slack n a j)
    (ha : slack n a i ≠ 0) (hb : slack n b j ≠ 0) :
    (root a + root b = 0 ∨ root i + root j = 0) ∧
    root i * root j = -(spin n * root a * root b) := by
  have h₁ := next_row hn hab hij h ha hb
  have h₂ := next_row hn hab.symm hij.symm
    (show slack n b j * slack n a i = slack n a j * slack n b i by
      rw [mul_comm,mul_comm (slack n a j),h]) hb ha
  have hbi : slack n b i ≠ 0 := (mul_ne_zero_iff.mp (h ▸ mul_ne_zero ha hb :
    slack n b i * slack n a j ≠ 0)).1
  have hl := Cubic.slack_lines hij h
  have hs : root a + root b = 0 ∨ root i + root j = 0 := by
    by_cases ht : root a + root b = 0
    · exact .inl ht
    exact .inr (Cubic.axial hn hc hab h₂ h₁ ht (mt (Cubic.zero_at hn).mpr ha)
      (mt (Cubic.zero_at hn).mpr hbi) hl).1
  have he := Cubic.equation ((root_inj n).ne hab.symm) hl
  have hz : spin n * (root a+root b) * (root i+root j) = 0 := by
    rcases hs with ht|ht <;> rw [ht] <;> ring
  rw [hz] at he
  exact ⟨hs,eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left (Cubic.twist_ne hn))⟩

omit [NeZero n] in
theorem sufficient (hs : root a + root b = 0 ∨ root i + root j = 0)
    (he : root i * root j = -(spin n * root a * root b)) :
    slack n a i * slack n b j = slack n b i * slack n a j := by
  have hq : (1+spin n) * (root i*root j+spin n*root a*root b) =
      spin n * (root a+root b) * (root i+root j) := by
    rw [he]
    rcases hs with ht|ht <;> rw [ht] <;> ring
  have h : ((root i-root a)*(root i-spin n*root a)) * ((root j-root b)*(root j-spin n*root b)) =
      ((root i-root b)*(root i-spin n*root b)) * ((root j-root a)*(root j-spin n*root a)) := by
    linear_combination (root j-root i)*(root b-root a)*hq
  rw [← Cubic.precise,← Cubic.precise,← Cubic.precise,← Cubic.precise] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  have hn : (4:ℂ) * (Cubic.half n)^2 * root a * root b * root i * root j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (Complex.exp_ne_zero _))) (Cubic.nz a)) (Cubic.nz b)) (Cubic.nz i)) (Cubic.nz j)
  apply mul_left_cancel₀ hn
  linear_combination h

end Minor


end RankCompetition.NR01.Gale.Flag
