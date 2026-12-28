module

public import LogRank.ShiftSeparate

/-! Binary differences stay in the product of two real row spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


open ProductGrowth Paths

def change (t : Y → Y) (f : X → Y → Bool) (x : X) (y : Y) := xor (f x y) (f x (t y))

def rows (f : X → Y → Bool) : Angle.Functions Y :=
  Submodule.span ℝ (Set.range (signed f).row)

theorem dim_rows (f : X → Y → Bool) : dim (rows f) = (signed f).rank :=
  Matrix.finrank_span_range_row _

variable {T : I → Y → Y} {f : X → Y → Bool}

omit [Fintype X] [Fintype Y] in
theorem mem_rows (f : X → Y → Bool) (x : X) : signed f x ∈ rows f :=
  Submodule.subset_span ⟨x,rfl⟩

omit [Fintype X] [Fintype Y] in
theorem plus_ones (f : X → Y → Bool) (x : X) :
    signed f x * signed f x = (fun _ => (1:ℝ)) := by
  funext y
  cases h : f x y <;> simp [signed,h]

omit [Fintype X] [Fintype Y] in
theorem change_eq (f : X → Y → Bool) (t : Y → Y) (x : X) :
    signed (change t f) x = signed f x * (signed f x ∘ t) := by
  funext y
  cases a : f x y <;> cases b : f x (t y) <;> simp [signed,change,a,b]

theorem change_rank (t : Y → Y) (f : X → Y → Bool) :
    (signed (change t f)).rank ≤ (signed f).rank ^ 2 := by
  have hu : rows (change t f) ≤ rows f * pull t (rows f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change signed (change t f) x ∈ _
    rw [change_eq]
    exact Submodule.mul_mem_mul (mem_rows _ x) ⟨signed f x,mem_rows f x,rfl⟩
  rw [← dim_rows,← dim_rows,sq]
  exact (Submodule.finrank_mono hu).trans ((dim_mul _ _).trans
    (Nat.mul_le_mul_left _ (dim_pull _ _)))

omit [Fintype X] [Fintype Y] in
theorem equality_at (t : Y → Y) {a b : X} (h : change t f a = change t f b) (y : Y) :
    (signed f a * signed f b) (t y) = (signed f a * signed f b) y := by
  have he := congrFun h y
  cases ha : f a y <;> cases hb : f b y <;>
    cases hc : f a (t y) <;> cases hd : f b (t y) <;>
      simp [signed,change,ha,hb,hc,hd] at he ⊢

end LogRank.Translates
