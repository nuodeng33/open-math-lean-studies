import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Abel

/-! A finite two-hole proof of Marshall Hall Jr.'s difference theorem
(Proc. Amer. Math. Soc. 3 (1952), 584-587). The monotonically increasing
set records target values, not iteration histories. -/

namespace OrbitBudget
open scoped Classical
variable {I A : Type} [AddCommGroup A]

/-- Given two unused labels, fill one of them. A target recorded in S can only
be attached to an already recorded reflected source. The second hole is new. -/
theorem hall_fill [Fintype A] (w : I → A) (a b : I) (f g : I ≃ A)
    (ok : ∀ i, i ≠ a → i ≠ b → g i = f i + w i)
    (S : Finset A) (fresh : g b ∉ S)
    (old : ∀ i, i ≠ a → i ≠ b → g i ∈ S → g a + g b - w a - f i ∈ S) :
    ∃ F G : I ≃ A, ∀ i, i ≠ b → G i = F i + w i := by
  let c := f.symm (g a - w a)
  have hc : f c = g a - w a := f.apply_symm_apply _
  by_cases hca : c = a
  · rw [hca] at hc
    refine ⟨f,g,fun i hi => ?_⟩
    by_cases h : i = a
    · subst i; exact (sub_eq_iff_eq_add.mp hc.symm)
    exact ok i h hi
  let F := (Equiv.swap a c).trans f
  have hFa : F a = f c := by simp [F]
  have hrest (i : I) (hia : i ≠ a) (hic : i ≠ c) : F i = f i :=
    congrArg f (Equiv.swap_apply_of_ne_of_ne hia hic)
  by_cases hcb : c = b
  · refine ⟨F,g,fun i hi => ?_⟩
    by_cases h : i = a
    · subst i; rw [hFa]; exact sub_eq_iff_eq_add.mp hc.symm
    rw [hrest i h (hcb.symm ▸ hi)]
    exact ok i h hi
  let G := (Equiv.swap c b).trans g
  have hGc : G c = g b := by simp [G]
  have hGb : G b = g c := by simp [G]
  have hconst : G c + G b - w c = g a + g b - w a := by
    rw [hGc, hGb, ok c hca hcb, hc]
    abel
  have newok : ∀ i, i ≠ c → i ≠ b → G i = F i + w i := by
    intro i hic hib
    have hGi : G i = g i := congrArg g (Equiv.swap_apply_of_ne_of_ne hic hib)
    rw [hGi]
    by_cases h : i = a
    · subst i; rw [hFa]; exact sub_eq_iff_eq_add.mp hc.symm
    rw [hrest _ h hic, ok i h hib]
  have newfresh : G b ∉ insert (g b) S := by
    rw [hGb,Finset.mem_insert]
    rintro (he | he)
    · exact hcb (g.injective he)
    have hv := old c hca hcb he
    rw [hc, show g a + g b - w a - (g a - w a) = g b by abel] at hv
    exact fresh hv
  have newold : ∀ i, i ≠ c → i ≠ b → G i ∈ insert (g b) S →
      G c + G b - w c - F i ∈ insert (g b) S := by
    intro i hic hib hi
    rw [hconst]
    by_cases h : i = a
    · subst i
      rw [hFa, hc, show g a + g b - w a - (g a - w a) = g b by abel]
      exact Finset.mem_insert_self _ _
    have hGi : G i = g i := congrArg g (Equiv.swap_apply_of_ne_of_ne hic hib)
    rw [hGi,Finset.mem_insert] at hi
    rw [hrest _ h hic]
    exact Finset.mem_insert_of_mem (old i h hib (hi.resolve_left fun h' => hib (g.injective h')))
  exact hall_fill w c b F G newok (insert (g b) S) newfresh newold
termination_by Fintype.card A - S.card
decreasing_by
  have hk : S.card < Fintype.card A := by
    have hh : S ≠ Finset.univ := by intro h; exact fresh (h.symm ▸ Finset.mem_univ _)
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hh)
  rw [Finset.card_insert_of_notMem fresh]
  omega

theorem hall_partial [Fintype A] (e : I ≃ A) (w : I → A) (b : I) (S : Finset I) :
    ∃ F G : I ≃ A, ∀ i ∈ S, i ≠ b → G i = F i + w i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨e,e,by simp⟩
  | @insert a S _ ih =>
      obtain ⟨f,g,h⟩ := ih
      let v : I → A := fun i => if i = a then w a else g i - f i
      have hold : ∀ i, i ≠ a → i ≠ b → g i = f i + v i := by
        intro i hi _
        simp [v,hi]
      obtain ⟨F,G,hnew⟩ := hall_fill v a b f g hold ∅ (by simp) (by simp)
      refine ⟨F,G,fun i hi hb => ?_⟩
      rw [hnew i hb]
      by_cases ha : i = a
      · simp [v,ha]
      · rw [Finset.mem_insert] at hi
        have he := h i (hi.resolve_left ha) hb
        simp [v,ha,he]

/-- A sequence in a finite abelian group is a pointwise difference of two
permutations if its length is the group order and the sum is zero. -/
theorem hall_difference [Fintype A] [Fintype I] (e : I ≃ A) (w : I → A)
    (h : ∑ i, w i = 0) : ∃ F G : I ≃ A, ∀ i, F i - G i = w i := by
  let b := e.symm 0
  obtain ⟨f,g,hg⟩ := hall_partial e w b Finset.univ
  have he : ∀ i, i ≠ b → g i - f i - w i = 0 := by
    intro i hi
    rw [hg i (Finset.mem_univ i) hi]
    abel
  have hb : g b - f b - w b = 0 := by
    calc
      _ = ∑ i, (g i - f i - w i) := by
        symm
        exact Finset.sum_eq_single b (fun i _ hi => he i hi) (by simp)
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,h,
          Equiv.sum_comp g (fun a => a), Equiv.sum_comp f (fun a => a)]
        simp
  refine ⟨g,f,fun i => sub_eq_zero.mp ?_⟩
  by_cases hi : i = b
  · rw [hi]
    exact hb
  exact he i hi

end OrbitBudget
