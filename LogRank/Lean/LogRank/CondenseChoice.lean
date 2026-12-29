module

public import LogRank.CondenseBasis

/-! Each vertex records one color and two lists of sample positions bounded by the parent rank plus one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

abbrev Box (X Y : Type) := Finset X × Finset Y
abbrev Word (X Y : Type) (m : ℕ) := Fin m → X × Y
abbrev Rule (X Y : Type) (m : ℕ) := Word X Y m → Box X Y → Box X Y

def xs (w : Word X Y m) (i : Fin m) := (w i).1
def ys (w : Word X Y m) (i : Fin m) := (w i).2

abbrev portion (f : X → Y → Bool) (K : Box X Y) := Subtable.cut f K.1 K.2
abbrev sample (f : X → Y → Bool) (w : Word X Y m) (i j : Fin m) := f (xs w i) (ys w j)

def Contains (w : Word X Y m) (S T : Finset (Fin m)) (K : Box X Y) : Prop :=
  (∀ i ∈ S, xs w i ∈ K.1) ∧ (∀ j ∈ T, ys w j ∈ K.2)

abbrev Ticket (m d : ℕ) := Bool × Subtable.Index m (d+1) × Subtable.Index m (d+1)

def read (f : X → Y → Bool) (z : Ticket m d) (w : Word X Y m) (K : Box X Y) : Box X Y :=
  let M := colorMatrix f z.1
  (window M K.1 K.2 (xs w) (Subtable.uses z.2.1),
    window Mᵀ K.2 K.1 (ys w) (Subtable.uses z.2.2))

def choices (f : X → Y → Bool) (m d : ℕ) : Finset (Rule X Y m) :=
  (univ : Finset (Ticket m d)).image (read f)

variable {f : X → Y → Bool} {w : Word X Y m} {K : Box X Y}
  {S T : Finset (Fin m)} {p : Rule X Y m}

theorem trim (h : Contains w S T K) (hr : (commMatrix (portion f K)).rank ≤ d) (b : Bool) :
    ∃ p ∈ choices f m d, Contains w S T (p w K) ∧
      (colorMatrix (portion f (p w K)) b).rank ≤
        (colorMatrix (Subtable.cut (sample f w) S T) b).rank := by
  let M := colorMatrix f b
  have hd : (slab M K.1 K.2).rank ≤ d+1 :=
    (color_rank_le (portion f K) b).trans (Nat.succ_le_succ hr)
  have ht : (slab Mᵀ K.2 K.1).rank ≤ d+1 := by
    rw [slab,← transpose_submatrix,rank_transpose]
    exact hd
  obtain ⟨u,hu⟩ := record h.1 hd
  obtain ⟨v,hv⟩ := record h.2 ht
  refine ⟨read f (d := d) (b,u,v),mem_image_of_mem _ (mem_univ _),?_⟩
  let P := (window M K.1 K.2 (xs w) (Subtable.uses u),
    window Mᵀ K.2 K.1 (ys w) (Subtable.uses v))
  change Contains w S T P ∧ (slab M P.1 P.2).rank ≤
    (M.submatrix (Pick (xs w) S) (Pick (ys w) T)).rank
  unfold P
  rw [hu,hv]
  exact ⟨⟨fun i hi => stays hi (h.1 i hi),fun j hj => stays hj (h.2 j hj)⟩,meet h.1⟩

end LogRank.Condense
