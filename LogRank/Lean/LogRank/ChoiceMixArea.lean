module

public import LogRank.ChoiceMixCount

/-! A single four-input gate cubes the relative area bound up to a factor of 32. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree

open Finset
open scoped Classical
variable {X Y Z : Type} {K : ℕ} {f : X → Y → Bool}

def active (S : Finset (X × Z)) := S.image Prod.fst

def branch [Fintype Z] (S : Finset (X × Z)) (x : X) :=
  univ.filter fun z => (x,z) ∈ S

theorem active_pos {S : Finset (X × Z)} (h : S.Nonempty) : (active S).Nonempty :=
  h.image Prod.fst

theorem branch_mem [Fintype Z] {S : Finset (X × Z)} {x : X} {z : Z} (h : z ∈ branch S x) :
    (x,z) ∈ S := (mem_filter.mp h).2

theorem branch_pos [Fintype Z] {S : Finset (X × Z)} {x : X} (hx : x ∈ active S) :
    (branch S x).Nonempty := by
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hx
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,hu⟩⟩

theorem branch_total [Fintype Z] (S : Finset (X × Z)) :
    S.card = ∑ x ∈ active S, (branch S x).card := by
  refine (card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := active S) (fun _ h => mem_image_of_mem _ h)).trans ?_
  apply sum_congr rfl
  intro x _
  have he : S.filter (fun z => z.1 = x) = (branch S x).image (Prod.mk x) := by
    ext ⟨u,v⟩
    by_cases h : u = x
    · subst u
      simp [branch]
    simp [branch,h,Ne.symm h]
  rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem Cap.step_bound [Fintype X] [Fintype Y] (h : Cap f K) :
    Cap (step f) (32 * K^3 * (Fintype.card X * Fintype.card Y)) := by
  intro S T t ht
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp [hS]
  rcases T.eq_empty_or_nonempty with hT|hT
  · simp [hT]
  have hp (x) (hx : x ∈ active S) (y) (hy : y ∈ active T) :=
    shape (f := f) x y (branch_pos hx) (branch_pos hy) t
      (fun u hu v hv => ht _ (branch_mem hu) _ (branch_mem hv))
  rw [branch_total S,branch_total T]
  refine (crossed (M := 4*K*(Fintype.card X * Fintype.card Y)) (L := 4*K^2)
    (active_pos hS) (active_pos hT) (a := fun x => (branch S x).card)
    (b := fun y => (branch T y).card) (fun y => firm f (branch T y))
    (fun x => firm (Function.swap f) (branch S x)) ?_ ?_
    (fun y _ => firm_le h (branch T y)) (fun x _ => firm_le h.swap (branch S x))
    (fun x hx y hy => (hp x hx y hy).2.2)).trans_eq (by ring)
  · intro x hx
    have hc : active T ⊆ loose (Function.swap f) (branch S x) :=
      fun y hy => (hp x hx y hy).2.1
    rw [mul_comm, mul_comm (Fintype.card X)]
    exact (Nat.mul_le_mul_right _ (card_le_card hc)).trans (loose_le h.swap _)
  intro y hy
  have hc : active S ⊆ loose f (branch T y) :=
    fun x hx => (hp x hx y hy).1
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (card_le_card hc)).trans (loose_le h _)

end LogRank.ChoiceTree
