module

public import LogRank.PolarAdaptive

/-! The row and column closures of a monochromatic leaf still form a monochromatic rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {l : Fin m → X} {e : Fin m → Y}
    {S T : Finset (Fin m)} {a : Bool}

def hull [Fintype X] (f : X → Y → Bool) (a : Bool) (l : Fin m → X)
    (S : Finset (Fin m)) :=
  univ.filter fun x => ∀ y, (∀ i ∈ S, f (l i) y = a) → f x y = a

theorem covers [Fintype X] (f : X → Y → Bool) (a : Bool)
    (l : Fin m → X) {i : Fin m} (hi : i ∈ S) : l i ∈ hull f a l S :=
  mem_filter.mpr ⟨mem_univ _,fun _ h => h i hi⟩

theorem mem_hull [Fintype X] {x : X} :
    x ∈ hull f a l S ↔ ∀ y, (∀ i ∈ S, f (l i) y = a) → f x y = a := by
  simp only [hull,mem_filter,mem_univ,true_and]

theorem applied [Fintype X] [Fintype Y] {x : X} {y : Y}
    (hm : ∀ i ∈ S, ∀ j ∈ T, f (l i) (e j) = a)
    (hx : x ∈ hull f a l S) (hy : y ∈ hull (Function.swap f) a e T) :
    f x y = a :=
  (mem_hull.mp hx) y fun i hi => (mem_hull.mp hy) (l i) (hm i hi)

def mask (l : Fin m → X) (f : X → Y → Bool) (a : Bool) (S : Finset (Fin m)) :=
  (colorMatrix f (!a))ᵀ.submatrix id (fun i : S => l i.val)

theorem zero_mask (l : Fin m → X) (f : X → Y → Bool) (a : Bool)
    {S : Finset (Fin m)} (i : S) (y : Y) :
    mask l f a S y i = 0 ↔ f (l i) y = a := by
  simp only [mask,submatrix_apply,id_eq,transpose_apply,colorMatrix_apply]
  cases a <;> cases f (l i) y <;> simp

theorem mask_rank [Fintype X] [Fintype Y] (l : Fin m → X) (f : X → Y → Bool)
    (a : Bool) (S : Finset (Fin m)) :
    (mask l f a S).rank ≤ (commMatrix f).rank+1 := by
  unfold mask
  apply (Matrix.rank_submatrix_le _ _ _).trans
  rw [rank_transpose]
  exact color_rank_le _ _

end LogRank.Subtable
