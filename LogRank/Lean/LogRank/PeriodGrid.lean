module

public import LogRank.PeriodUnion
public import LogRank.PredictionTransfer
public import LogRank.RankDrop
public import LogRank.Width

/-! Faithful coordinates from actual rows, including after a column restriction. -/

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

def col (f : X → Y → Bool) (A : Finset X) (y : Y) (x : A) := Paths.signed f x y

def grid (f : X → Y → Bool) (A : Finset X) (B : Finset Y) : Matrix A B ℝ :=
  Matrix.of fun x y => col f A y x

def size (f : X → Y → Bool) (A : Finset X) (B : Finset Y) : ℕ := (grid f A B).rank

def inside (hs : S ⊆ A) (x : S) : A := ⟨x,hs x.property⟩

omit [Fintype X] [Fintype Y] in
theorem column_unit (f : X → Y → Bool) (A : Finset X) (y : Y) (x : A) :
    (col f A y x)^2 = 1 := by
  cases he : f x y <;> norm_num [col,Paths.signed,he]

omit [Fintype X] [Fintype Y] in
theorem positive_size (f : X → Y → Bool) (ha : A.Nonempty) (hb : B.Nonempty) :
    0 < size f A B := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  rw [size,← Matrix.finrank_span_range_col]
  apply finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨(grid f A B).col ⟨y,hy⟩,Submodule.subset_span (Set.mem_range_self _)⟩,fun he => ?_⟩
  let i : A := ⟨x,hx⟩
  have hz : col f A y i = 0 := congrFun (congrArg Subtype.val he) i
  simpa [hz] using column_unit f A y i

theorem ambient_size (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    size f A B ≤ (bitMatrix f).rank + 1 :=
  (Matrix.rank_submatrix_le (Paths.signed f) (Subtype.val : ↥A → X) (Subtype.val : ↥B → Y)).trans
    (Paths.signed_rank f)

omit [Fintype X] [Fintype Y] in
theorem smaller (f : X → Y → Bool) (ha : S ⊆ A) (hb : V ⊆ B) :
    size f S V ≤ size f A B :=
  Matrix.rank_submatrix_le (grid f A B) (inside ha) (inside hb)

def coords (f : X → Y → Bool) (a : Fin h → A) (y : Y) := col f A y ∘ a

omit [Fintype X] [Fintype Y] in
theorem size_coords (f : X → Y → Bool) (a : Fin h → A) (B : Finset Y) :
    dimension (coords f a) B = ((grid f A B).submatrix a id).rank := by
  have he : Set.range ((grid f A B).submatrix a id).col = coords f a '' (B : Set Y) := by
    ext w
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,y.property,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  rw [dimension,← he,Matrix.finrank_span_range_col]

omit [Fintype X] [Fintype Y] in
theorem faithful (hr : size f A B = h) : ∃ a : Fin h → A,
    dimension (coords f a) B = h ∧ ∀ V ⊆ B, size f A V ≤ dimension (coords f a) V := by
  let M := grid f A B
  obtain ⟨b,hi,_⟩ := code_columns Mᵀ
  have ha : Mᵀ.rank = h := (Matrix.rank_transpose M).trans hr
  let e := (Fin.castOrderIso ha).symm.toEquiv
  let a := b ∘ e
  have hli : LinearIndependent ℝ (M.submatrix a id).row := hi.comp e e.injective
  have he : (M.submatrix a id).rank = h := by
    rw [← Matrix.finrank_span_range_row,finrank_span_eq_card hli,Fintype.card_fin]
  refine ⟨a,(size_coords _ _ _).trans he,fun V hv => ?_⟩
  rw [size_coords]
  have hz := rank_cross M a (inside hv)
  rw [he,show M.rank = h from hr] at hz
  exact Nat.le_of_add_le_add_left hz

end LogRank.Periods
