import JetPolar
import Mathlib.Basic.Real.Basic

namespace JetChoices

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Word (ι : Type) := ι → Bool

def moment (w : Word ι → ℤ) (i j : ι) :=
  ∑ s, if s i = s j then w s else -w s

theorem pairExt {w : Word ι → ℤ} (hw : ∀ s, 0 ≤ w s) (ht : ∑ s, w s = 1024)
    {i j : ι} (hm : moment w i j % 2048 = 1024)
    {s t : Word ι} (hs : 0 < w s) (hu : 0 < w t) :
    (s i = s j ↔ t i = t j) := by
  let u := fun x : Word ι => if x i = x j then w x else -w x
  have ub : ∀ x, u x ≤ w x := by
    intro x
    unfold u
    have := hw x
    split <;> omega
  have lb : ∀ x, -w x ≤ u x := by
    intro x
    unfold u
    have := hw x
    split <;> omega
  have hi := sum_le_sum (s := univ) (fun x _ => ub x)
  have lo := sum_le_sum (s := univ) (fun x _ => lb x)
  rw [sum_neg_distrib] at lo
  change (∑ x, u x)%2048 = 1024 at hm
  have he : (∑ x, u x) = 1024 ∨ (∑ x, u x) = -1024 := by omega
  rcases he with he|he
  · have hyp (x : Word ι) (hx : 0 < w x) : x i = x j := by
      by_contra hn
      have fl : u x < w x := by simp [u,hn]; omega
      have bad := sum_lt_sum (s := univ) (fun y _ => ub y) ⟨x,mem_univ _,fl⟩
      omega
    exact iff_of_true (hyp s hs) (hyp t hu)
  · have hyp (x : Word ι) (hx : 0 < w x) : x i ≠ x j := by
      intro hn
      have fl : -w x < u x := by simp [u,hn]; omega
      have bad := sum_lt_sum (s := univ) (fun y _ => lb y) ⟨x,mem_univ _,fl⟩
      rw [sum_neg_distrib] at bad
      omega
    exact iff_of_false (hyp s hs) (hyp t hu)

theorem concentrated {w : Word ι → ℤ} (hw : ∀ s, 0 ≤ w s) (ht : ∑ s, w s = 1024)
    (i : ι) (hm : ∀ j, i ≠ j → moment w i j % 2048 = 1024)
    {s t : Word ι} (hs : 0 < w s) (hu : 0 < w t) : t = s ∨ t = flip s := by
  have h (j : ι) : s i = s j ↔ t i = t j := by
    by_cases hj : i = j
    · subst j
      simp
    exact pairExt hw ht (hm j hj) hs hu
  by_cases e : t i = s i
  · left
    funext j
    have hv := h j
    cases hsi : s i <;> cases hti : t i <;> cases hj : s j <;> cases hk : t j <;> grind
  · right
    funext j
    have hv := h j
    unfold flip
    cases hs : s i <;> cases ht : t i <;> cases hj : s j <;> cases hk : t j <;> grind

theorem large {w : Word ι → ℤ} (hw : ∀ s, 0 ≤ w s) (ht : ∑ s, w s = 1024)
    (i : ι) (hm : ∀ j, i ≠ j → moment w i j % 2048 = 1024) :
    ∃ s, 512 ≤ w s ∧ ∀ t, t ≠ s → t ≠ flip s → w t = 0 := by
  obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ s, w s ≠ 0 by omega)
  have hpos : 0 < w s := lt_of_le_of_ne (hw s) (Ne.symm hs)
  have cap : ∑ t ∈ ({s,flip s} : Finset (Word ι)), w t = 1024 := by
    rw [← ht]
    apply sum_subset (subset_univ _)
    intro t _ hn
    simp only [mem_insert,mem_singleton] at hn
    by_contra h
    exact hn (concentrated hw ht i hm hpos (lt_of_le_of_ne (hw t) (Ne.symm h)))
  have diff : s ≠ flip s := by
    intro en
    have hi := congrFun en i
    unfold flip at hi
    cases e : s i <;> simp [e] at hi
  rw [sum_pair diff] at cap
  have pick : ∃ t, 512 ≤ w t := by
    by_cases h : 512 ≤ w s
    · exact ⟨s,h⟩
    exact ⟨flip s,by omega⟩
  obtain ⟨p,hp⟩ := pick
  refine ⟨p,hp,?_⟩
  intro t e e'
  by_contra h
  exact (concentrated hw ht i hm (show 0 < w p by omega)
    (lt_of_le_of_ne (hw t) (Ne.symm h))).elim e e'

end JetChoices
