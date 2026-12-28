module

public import LogRank.GrowthTrace

/-! The span of products of bit columns with at most one factor
from each pool. Restriction to the zero set follows by subtraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


def tests (f : X → Y → Bool) (S : ℕ → Finset Y) : ℕ → Set (X → ℝ)
  | 0 => {fun _ => 1}
  | n+1 => tests f S n ∪
    {w | ∃ y ∈ S n, ∃ v ∈ tests f S n, w = restrictTo f y true v}

def products (f : X → Y → Bool) (S : ℕ → Finset Y) (n : ℕ) : Functions X :=
  Submodule.span ℝ (tests f S n)

variable {S : ℕ → Finset Y}

omit [Fintype X] [Fintype Y] in
theorem product_one : (fun _ => 1) ∈ products f S 0 :=
  Submodule.subset_span (by simp [tests])

omit [Fintype X] [Fintype Y] in
theorem products_mono : Monotone (products f S) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Submodule.span_mono
  rw [tests.eq_2]
  exact Set.subset_union_left

omit [Fintype X] [Fintype Y] in
theorem product_true {y : Y} (hy : y ∈ S m) {v : X → ℝ} (hv : v ∈ products f S m) :
    restrictTo f y true v ∈ products f S (m+1) := by
  let W := products f S (m+1)
  induction hv using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rw [tests.eq_2]
    exact Or.inr ⟨y,hy,x,hx,rfl⟩
  | zero =>
    convert W.zero_mem using 1
    ext; simp [restrictTo]
  | add x y' _ _ hx hy' =>
    convert W.add_mem hx hy' using 1
    ext; simp [restrictTo]; split <;> simp
  | smul a x _ hx =>
    convert W.smul_mem a hx using 1
    ext; simp [restrictTo]

omit [Fintype X] [Fintype Y] in
theorem product_splits : Splits f (S m) (products f S m) (products f S (m+1)) := by
  intro y hy b v hv
  have ht := product_true hy hv
  cases b
  · have he : restrictTo f y false v = v - restrictTo f y true v := by
      ext x; cases hx : f x y <;> simp [restrictTo,hx]
    rw [he]
    exact Submodule.sub_mem _ (products_mono (Nat.le_succ m) hv) ht
  exact ht

end LogRank.Angle
