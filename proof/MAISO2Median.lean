module

public import MAISO2Information
public import MAISO2Matrix

@[expose] public section

/-! Reliable search on an ordered alphabet: split either immediately
before or immediately after a weighted median. At least half of the
total rival mass is cut, summing over these two choices. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

open Finset
variable [LinearOrder I]
def crossMass (w : I → ℝ) (s : I → Prop) (i : I) :=
  ∑ j, if (s i ↔ s j) then 0 else w j

def rival (w : I → ℝ) (i : I) := ∑ j, if j=i then 0 else w j

theorem median_mass [Nonempty I] (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ m, (∑ j, w j) ≤ 2 * (∑ j, if j ≤ m then w j else 0) ∧
          (∑ j, w j) ≤ 2 * (∑ j, if m ≤ j then w j else 0) := by
  let s := univ.filter (fun m => (∑ j, w j) ≤ 2 * (∑ j, if j ≤ m then w j else 0))
  have hmax := Finset.univ_nonempty (α:=I)
  let z := univ.max' hmax
  have hs : s.Nonempty := by
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have he (j : I) : j ≤ z := le_max' _ _ (mem_univ _)
    simp only [he,if_true]
    linarith [Finset.sum_nonneg (s:=univ) (fun i _ => hw i)]
  let m := s.min' hs
  refine ⟨m,(mem_filter.mp (min'_mem s hs)).2,?_⟩
  have hh : 2 * (∑ j, if j < m then w j else 0) ≤ ∑ j, w j := by
    let T := univ.filter (fun j => j < m)
    by_cases ht : T.Nonempty
    · let r := T.max' ht
      have hr : r < m := (mem_filter.mp (max'_mem T ht)).2
      have he (j : I) : j < m ↔ j ≤ r :=
        ⟨fun hj => le_max' T j (mem_filter.mpr ⟨mem_univ _,hj⟩),fun hj => hj.trans_lt hr⟩
      have hn : r ∉ s := fun h => hr.not_ge (min'_le _ _ h)
      simp only [s,mem_filter,Finset.mem_univ,true_and,not_le] at hn
      simp_rw [he]
      exact hn.le
    · have he (j : I) : ¬ j < m := fun h => ht ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simp only [he,if_false,sum_const_zero,mul_zero]
      exact sum_nonneg (fun i _ => hw i)
  have he : (∑ j, if j < m then w j else 0)+(∑ j, if m ≤ j then w j else 0) = ∑ j,w j := by
    rw [←sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    by_cases hj : j < m
    · simp [hj,hj.not_ge]
    · simp [hj,not_lt.mp hj]
  linarith

omit [LinearOrder I] in
theorem cross_nonneg (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (s : I → Prop) (i : I) :
    0 ≤ crossMass w s i := sum_nonneg (fun j _ => by split; exact le_rfl; exact hw j)

theorem median_split [Nonempty I] (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ m, ∀ i, rival w i ≤ 2*(crossMass w (fun j => m ≤ j) i + crossMass w (fun j => m < j) i) := by
  obtain ⟨m,h1,h2⟩ := median_mass w hw
  refine ⟨m,fun i => ?_⟩
  have hr : rival w i ≤ ∑ j,w j := sum_le_sum (fun j _ => by split; exact hw j; exact le_rfl)
  have hl := cross_nonneg w hw (fun j => m ≤ j) i
  have hu := cross_nonneg w hw (fun j => m < j) i
  rcases lt_trichotomy i m with lt|eq|gt
  · have he : crossMass w (fun j => m ≤ j) i = ∑ j, if m ≤ j then w j else 0 := by
      unfold crossMass
      refine sum_congr rfl ?_
      intro j _
      by_cases h : m ≤ j <;> simp [lt.not_ge,h]
    linarith
  · subst i
    have he : rival w m = crossMass w (fun j => m ≤ j) m + crossMass w (fun j => m < j) m := by
      unfold crossMass rival
      rw [←sum_add_distrib]
      refine sum_congr rfl ?_
      intro j _
      rcases lt_trichotomy j m with l|e|g
      · simp [l.ne,l.not_ge,l.asymm]
      · simp [e]
      · simp [g.ne',g.le,g]
    linarith
  · have he : crossMass w (fun j => m < j) i = ∑ j, if j ≤ m then w j else 0 := by
      unfold crossMass
      refine sum_congr rfl ?_
      intro j _
      by_cases h : m < j
      · simp [gt,h,h.not_ge]
      · simp [gt,h,not_lt.mp h]
    linarith

#print axioms median_split

end
end MAIS.O2.Radius
