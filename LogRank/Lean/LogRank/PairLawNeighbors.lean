module

public import LogRank.PairLawSurface

/-! Joint probabilities of the chosen color are controlled using the neighborhood of one vertex and its complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairLaw

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick
variable {a b c p δ ε t : ℝ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {w : Bool}
variable {S : Finset X} {T : Finset Y}

def overlap (f : X → Y → Bool) (w : Bool) (i x : X) :=
  mean fun y => hit f w i y * hit f w x y

def shortage (f : X → Y → Bool) (w : Bool) (p δ : ℝ) (T : Finset Y) :=
  univ.filter fun i => deg f w T i < (1-δ^2)*p

def exceptions (f : X → Y → Bool) (w : Bool) (p δ : ℝ) (x : X) :=
  shortage f w p δ (near f w x) ∪ shortage f w p δ (near f w x)ᶜ

omit [Fintype X] in
theorem overlap_eq (f : X → Y → Bool) (w : Bool) (i x : X) :
    overlap f w i x = prob (near f w x)*deg f w (near f w x) i := by
  unfold overlap deg
  rw [hit_eq f w x,← on_set]
  exact eq_of fun y => mul_comm _ _

omit [Fintype X] in
theorem overlap_rest (f : X → Y → Bool) (w : Bool) (i x : X) :
    deg f w univ i - overlap f w i x =
      prob (near f w x)ᶜ*deg f w (near f w x)ᶜ i := by
  change mean (hit f w i) - _ = _*Moment.avg _ _
  rw [overlap,← diff,← on_set,hit_eq f w x]
  apply eq_of
  intro y
  by_cases hy : y ∈ near f w x <;> simp [ind,hy]

theorem outside {x i : X} (he : i ∉ exceptions f w p δ x) :
    (1-δ^2)*p ≤ deg f w (near f w x) i ∧
    (1-δ^2)*p ≤ deg f w (near f w x)ᶜ i :=
  ⟨le_of_not_gt (fun h => he (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))),
    le_of_not_gt (fun h => he (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))⟩

variable [Nonempty X] [Nonempty Y]

theorem Surface.short (u : Surface f w p δ n) (ht : tiny n ≤ prob T) :
    prob (shortage f w p δ T) ≤ tiny n :=
  below fun _ hs => u.lower hs ht

theorem Surface.rare (u : Surface f w p δ n) {x : X} (hx : x ∈ good f w p δ) :
    prob (exceptions f w p δ x) ≤ 2*tiny n := by
  rw [two_mul]
  exact (union _ _).trans (add_le_add (u.short (u.large hx).1)
    (u.short (u.large hx).2))

end LogRank.PairLaw
