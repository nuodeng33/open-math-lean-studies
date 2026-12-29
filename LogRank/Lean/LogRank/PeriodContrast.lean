module

public import LogRank.PeriodGrid

/-! Opposite derivative colors and the signed differences they annihilate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {h c m L : ℕ} {f : X → Y → Bool} {A S T : Finset X} {B V : Finset Y}
variable {y z : Y} {b : Bool}

def side (f : X → Y → Bool) (A : Finset X) (y z : Y) (b : Bool) :=
  A.filter fun x => (f x y ^^ f x z) = b

def balanced (f : X → Y → Bool) (A : Finset X) (h : ℕ) (y z : Y) :=
  ∀ b, A.card ≤ 2*h * (side f A y z b).card

def contrast (f : X → Y → Bool) (A : Finset X) (y z : Y) (b : Bool) :=
  if b then col f A y - col f A z else col f A y + col f A z

omit [Fintype X] [Fintype Y] in
theorem contrast_zero (f : X → Y → Bool) (A : Finset X) (y z : Y) (b : Bool) (x : A) :
    contrast f A y z b x = 0 ↔ (f x y ^^ f x z) ≠ b := by
  cases b <;> cases hy : f x y <;> cases hz : f x z <;>
    norm_num [contrast,col,Paths.signed,hy,hz]

def space (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :=
  Submodule.span ℝ (Set.range (grid f A B).col)

omit [Fintype X] [Fintype Y] in
theorem col_mem (f : X → Y → Bool) (A : Finset X) (hy : y ∈ B) :
    col f A y ∈ space f A B :=
  Submodule.subset_span ⟨(⟨y,hy⟩ : B),rfl⟩

omit [Fintype X] [Fintype Y] in
theorem contrast_mem (f : X → Y → Bool) (A : Finset X) (hy : y ∈ B) (hz : z ∈ B)
    (b : Bool) : contrast f A y z b ∈ space f A B := by
  cases b
  · exact Submodule.add_mem _ (col_mem _ _ hy) (col_mem _ _ hz)
  exact Submodule.sub_mem _ (col_mem _ _ hy) (col_mem _ _ hz)

omit [Fintype X] [Fintype Y] in
theorem contrast_rank (f : X → Y → Bool) (A : Finset X) (hy : y ∈ B) (hz : V ⊆ B)
    (b : Bool) : (Matrix.of (fun x : A => fun z : V => contrast f A y z b x)).rank ≤
      size f A B := by
  rw [← Matrix.finrank_span_range_col,size,← Matrix.finrank_span_range_col]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact contrast_mem f A hy (hz z.property) b

omit [Fintype X] in
theorem either_half (S T U : Finset X) (h : S ⊆ T ∪ U) :
    S.card ≤ 2*T.card ∨ S.card ≤ 2*U.card := by
  have he := (card_le_card h).trans (card_union_le _ _)
  omega

omit [Fintype X] in
theorem predominant (S : Finset X) (g : X → Bool) :
    ∃ b, S.card ≤ 2 * (S.filter (fun x => g x = b)).card := by
  have he := either_half S (S.filter (fun x => g x = false)) (S.filter (fun x => g x = true))
    (by intro x hx;cases hg : g x <;> simp [hx,hg])
  exact he.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

end LogRank.Periods
