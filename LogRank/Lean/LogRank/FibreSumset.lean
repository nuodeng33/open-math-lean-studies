module

public import LogRank.FibreDisjoint

/-! Each pair of binary choices on the two test lists is realized by one actual input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {g : (Fin q → X) → B → Bool} {S : Finset B}
variable {M : Model g a} {t w : Fin k → Fin q × X}

def arm (M : Model g a) (t : Fin k → Fin q × X) (l : Bits k) (i : Fin k) :=
  if l i then (t i).2 else M.base

theorem on_arm (ht : Function.Injective (key t)) (x : Fin q → X)
    (l : Bits k) (hx : ∀ i, x (key t i) = arm M t l i) (z : S) :
    (∑ j ∈ axes t, M.d z.val (j,x j)) = point (vectors M S t) l z := by
  rw [axes,sum_image ht.injOn]
  apply sum_congr rfl
  intro i _
  rw [hx i]
  cases hb : l i <;> simp [arm,hb,vectors,key,M.zero]

theorem Pair.realize (h : Pair M S t w) (l r : Bits k) :
    ∃ x, M.values S x = point (vectors M S t) l + point (vectors M S w) r := by
  let x (j : Fin q) :=
    if j ∈ axes t then Function.extend (key t) (arm M t l) (fun _ => M.base) j
    else if j ∈ axes w then Function.extend (key w) (arm M w r) (fun _ => M.base) j
    else M.base
  have ht (i) : x (key t i) = arm M t l i := by
    unfold x
    rw [ite_eq_left (in_axes t i),h.injl.extend_apply]
  have hw (i) : x (key w i) = arm M w r i := by
    have hno : key w i ∉ axes t := fun hu => disjoint_left.mp h.disj hu (in_axes w i)
    unfold x
    rw [ite_eq_right hno,ite_eq_left (in_axes w i),h.injr.extend_apply]
  refine ⟨x,?_⟩
  funext z
  have hu : ∑ j ∈ axes t ∪ axes w, M.d z.val (j,x j) = ∑ j, M.d z.val (j,x j) := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    have hy : j ∉ axes t ∧ j ∉ axes w := by simpa using hj
    simp only [x,ite_eq_right hy.1,ite_eq_right hy.2,M.zero]
  change (∑ j, M.d z.val (j,x j)) = _ + _
  rw [← hu,sum_union h.disj,on_arm h.injl x l ht z,on_arm h.injr x r hw z]

theorem Pair.short [Fintype X] (h : Pair M S t w) : k ≤ 3*a := by
  apply two_cubes h.left.independent h.right.independent (univ.image (M.values S))
    ((M.small S).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h.size _)))
  intro l r
  obtain ⟨x,hx⟩ := h.realize l r
  exact mem_image.mpr ⟨x,mem_univ _,hx⟩

end LogRank.Fibre
