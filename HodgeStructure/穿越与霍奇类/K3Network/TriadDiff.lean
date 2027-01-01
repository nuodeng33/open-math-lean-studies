import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases

/-! A family of triples in an abelian group whose integral relations are
    precisely controlled by constant rows. -/

open Finset

namespace KSTriad

abbrev At (I : Type) := I × Fin 3

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]

def OnlyRows (z : At I → G) : Prop :=
  ∀ c : At I → ℤ, (∑ x, c x • z x) = 0 →
      ∀ i : I, ∀ a b : Fin 3, c (i,a) = c (i,b)

def mark {α : Type} [DecidableEq α] (x y : α) : ℤ := if y = x then 1 else 0

theorem pick (x : At I) (z : At I → G) : ∑ y, mark x y • z y = z x := by
  rw [Finset.sum_eq_single x]
  · simp [mark]
  · intro i _ h
    simp [mark,h]
  · simp

theorem unused (a b : Fin 3) : ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by
  revert a b
  decide

omit [Fintype I] in
theorem squeeze (x y u v : At I)
    (h : ∀ i : I, ∀ a b : Fin 3,
      (mark x (i,a) + mark y (i,a)) - (mark u (i,a) + mark v (i,a)) =
      (mark x (i,b) + mark y (i,b)) - (mark u (i,b) + mark v (i,b)))
    (t : At I) : mark x t + mark y t = mark u t + mark v t := by
  obtain ⟨i,a⟩ := t
  obtain ⟨d,hd,hd'⟩ := unused x.2 y.2
  obtain ⟨e,he,he'⟩ := unused u.2 v.2
  have h1 := h i a d
  have h2 := h i a e
  have hd1 : (i,d) ≠ x := fun c => hd (congrArg Prod.snd c)
  have hd2 : (i,d) ≠ y := fun c => hd' (congrArg Prod.snd c)
  have he1 : (i,e) ≠ u := fun c => he (congrArg Prod.snd c)
  have he2 : (i,e) ≠ v := fun c => he' (congrArg Prod.snd c)
  have nonneg (s r : At I) : 0 ≤ mark s r := by unfold mark; split <;> decide
  have hx := nonneg x (i,e)
  have hy := nonneg y (i,e)
  have hu := nonneg u (i,d)
  have hv := nonneg v (i,d)
  rw [show mark x (i,d) = 0 from ite_eq_right hd1, show mark y (i,d) = 0 from ite_eq_right hd2] at h1
  rw [show mark u (i,e) = 0 from ite_eq_right he1, show mark v (i,e) = 0 from ite_eq_right he2] at h2
  omega

/-- All ordered nonzero differences in the puncture set are distinct. -/
theorem sidon (z : At I → G) (hz : OnlyRows z)
    (x y u v : At I) (hxy : x ≠ y) (huv : u ≠ v)
    (h : z x - z y = z u - z v) : x = u ∧ y = v := by
  have hs : z x + z v = z u + z y := sub_eq_sub_iff_add_eq_add.mp h
  let c := fun t => mark x t + mark v t - (mark u t + mark y t)
  have hc : (∑ t, c t • z t) = 0 := by
    simp only [c, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, pick]
    exact sub_eq_zero.mpr hs
  have he := squeeze x v u y (hz c hc)
  constructor
  · have hx := he x
    by_contra hn
    simp [mark, hn, hxy] at hx
    split at hx <;> omega
  · have hv := he v
    by_contra hn
    simp [mark, Ne.symm huv, Ne.symm hn] at hv
    split at hv <;> omega

theorem no_collision (z : At I → G) (hz : OnlyRows z) :
    Function.Injective z := by
  intro x y h
  by_contra hn
  exact hn (sidon z hz x y y x hn (Ne.symm hn) (by rw [h])).1

end KSTriad