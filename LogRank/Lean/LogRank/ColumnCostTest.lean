module

public import LogRank.ColumnCostCount

/-! If a column did not lose much on a row, its original certificate works on that row with a controlled error factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable [Fintype I] {f : X → Y → Bool} {z : Matrix X Z ℝ} {P : Matrix Z Z ℝ}
  {A : Y → Matrix I Z ℝ} {G : X → Finset Y} {S T U : Finset X} {a p j : ℕ}

def Signal (f : X → Y → Bool) (z : Matrix X Z ℝ) (A : Y → Matrix I Z ℝ)
    (G : X → Finset Y) (k : ℕ) : Prop :=
  ∀ x y, y ∈ G x → ∃ (w : Z → ℝ) (u : I → ℝ),
    w ⬝ᵥ w ≤ k ∧ u ⬝ᵥ u ≤ k ∧ 1 ≤ w ⬝ᵥ z x ∧
    (∀ i, f i y ≠ f x y → w ⬝ᵥ z i = 0) ∧
    ∀ v, w ⬝ᵥ v = u ⬝ᵥ (A y) *ᵥ v

def kept (z : Matrix X Z ℝ) (P : Matrix Z Z ℝ) : Matrix X Z ℝ :=
  Matrix.of fun i => P *ᵥ z i

omit [Fintype X] in
theorem trial {y : Y} {b : Bool} (h : Signal f z A G k)
    (hs : S.Nonempty) (hx : ∀ i ∈ S, y ∈ G i ∧ f i y = b)
    (hu : ∀ i ∈ U, f i y ≠ b)
    (he : ∀ i ∈ S ∪ U, y ∉ loss A k (z i - P *ᵥ z i)) :
    Trial (kept z P) k S U := by
  choose w u hw using fun i : S => h i y (hx i i.property).1
  let R := fun i => A y *ᵥ (z i - P *ᵥ z i)
  have hh (i : X) (hi : i ∈ S ∪ U) : k*(R i ⬝ᵥ R i) ≤ 1/16 :=
    le_of_not_gt fun h₀ => he i hi (mem_filter.mpr ⟨mem_univ _,h₀⟩)
  apply from_pair (A := Matrix.of w) (B := Matrix.of u)
    (C := Matrix.of (fun j : U => -R j)) (by positivity) hs (fun i => (hw i).1)
    _ (fun i => (hw i).2.1)
  · intro j
    change (k:ℝ)*((-R j) ⬝ᵥ (-R j)) ≤ 1/16
    rw [neg_dotProduct,dotProduct_neg,neg_neg]
    exact hh j (mem_union_right _ j.property)
  · intro i j
    have h₀ := (hw i).2.2.2.1 j (by rw [(hx i i.property).2]; exact hu j j.property)
    have hv := (hw i).2.2.2.2 (z j - P *ᵥ z j)
    rw [dotProduct_sub,h₀,zero_sub] at hv
    change w i ⬝ᵥ (P *ᵥ z j) = u i ⬝ᵥ (-R j)
    rw [dotProduct_neg,← hv,neg_neg]
  · intro i
    have hv := (hw i).2.2.2.2 (z i - P *ᵥ z i)
    rw [dotProduct_sub] at hv
    have hm := (cs (u i) (R i)).trans ((mul_le_mul_of_nonneg_right
      (hw i).2.1 (nn _)).trans (hh i (mem_union_left _ i.property)))
    change 3/4 ≤ w i ⬝ᵥ (P *ᵥ z i)
    change _ = u i ⬝ᵥ R i at hv
    nlinarith only [hm,hv,(hw i).2.2.1,sq_nonneg (u i ⬝ᵥ R i-1/4)]

end LogRank.ColumnCost
