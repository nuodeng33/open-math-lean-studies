module

public import LogRank.PairLawEvent

/-! Pass from the mean on every sufficiently large event to an arbitrary bounded reweighting. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairLaw

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick
variable {a b c p δ ε t : ℝ}

variable [Fintype X] [Fintype Y] {S T : Finset X} {g h : X → ℝ}

variable [Nonempty X]

theorem below (h : ∀ S, tiny n ≤ prob S → a ≤ Moment.avg S g) :
    prob (univ.filter (fun x => g x < a)) ≤ tiny n := by
  let T := univ.filter (fun x => g x < a)
  by_contra! hp
  have hn : T.Nonempty := nonempty hp.le
  have hv : (∑ i ∈ T, g i) < ∑ _ ∈ T, a :=
    sum_lt_sum_of_nonempty hn fun i hi => (mem_filter.mp hi).2
  rw [← avg_times hn g,sum_const,nsmul_eq_mul] at hv
  exact hv.not_ge (mul_le_mul_of_nonneg_left (h T hp.le) (card_real hn).le)

theorem above (h : ∀ S, tiny n ≤ prob S → Moment.avg S g ≤ a) :
    prob (univ.filter (fun x => a < g x)) ≤ tiny n := by
  let T := univ.filter (fun x => a < g x)
  by_contra! hp
  have hn : T.Nonempty := nonempty hp.le
  have hv : (∑ _ ∈ T, a) < ∑ i ∈ T, g i :=
    sum_lt_sum_of_nonempty hn fun i hi => (mem_filter.mp hi).2
  rw [← avg_times hn g,sum_const,nsmul_eq_mul] at hv
  exact hv.not_ge (mul_le_mul_of_nonneg_left (h T hp.le) (card_real hn).le)

theorem charge (hs : prob S ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ i, g i ≤ b) (h₂ : ∀ i ∉ S, g i ≤ a) : mean g ≤ a + b*c := by
  have hh : mean g ≤ mean (fun i => a + b*ind S i) := by
    apply mono
    intro i
    by_cases hi : i ∈ S
    · simpa [ind,hi] using (h₁ i).trans (le_add_of_nonneg_left ha)
    simpa [ind,hi] using h₂ i hi
  rw [plus,const,times,chance] at hh
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs hb) _)

theorem weight (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ i, g i ≤ b)
    (hh : ∀ S, tiny n ≤ prob S → Moment.avg S g ≤ a)
    (hw : ∀ i, 0 ≤ h i) (hx : ∀ i, h i ≤ 1) :
    mean (fun i => h i*g i) ≤ a*mean h + b*tiny n := by
  let T := univ.filter fun x => a < g x
  have ht : prob T ≤ tiny n := above hh
  have hv : mean (fun i => h i*g i) ≤ mean (fun i => a*h i + b*ind T i) := by
    apply mono
    intro i
    have hn := mul_nonneg ha (hw i)
    by_cases hi : i ∈ T
    · simp only [ind,hi,ite_true,mul_one]
      exact ((mul_le_mul_of_nonneg_left (hc i) (hw i)).trans
        (mul_le_of_le_one_left hb (hx i))).trans (le_add_of_nonneg_left hn)
    simp only [ind,hi,ite_false,mul_zero,add_zero]
    rw [mul_comm (h i)]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt (fun h₀ =>
      hi (mem_filter.mpr ⟨mem_univ _,h₀⟩))) (hw i)
  rw [plus,times,times,chance] at hv
  exact hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht hb) _)

end LogRank.PairLaw
