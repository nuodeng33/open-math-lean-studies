module

public import LogRank.CornerCharge

/-! At a true entry, two small one-sided Jensen differences
force the fourth entry. The alternatives need not come from
a single fixed partition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

structure Test (f : X → Y → Bool) (b : Bool) (z : ℝ) (T : Potential X Y) : Prop where
  pos : 0 < z
  small : z < 1/2
  pay : Pays (colorMatrix f b) z T
  rows : ∀ x x' y, f x y = b → f x' y ≠ b → rowGap T z x x' y ≤ 1/8
  cols : ∀ x y y', f x y = b → f x y' ≠ b → colGap T z x y y' ≤ 1/8

omit [Fintype X] [Fintype Y] in
theorem Test.cross (h : Test f b z T) (h₀ : f x y = b) (h₁ : f x' y = b) (h₂ : f x y' = b)
    (hr : rowGap T z x x' y ≤ z/4) (hc : colGap T z x y y' ≤ z/4) :
    f x' y' = b := by
  by_contra hn
  have hp := h.pay x x' y y'
  simp only [colorMatrix_apply,ite_eq_left h₀,ite_eq_left h₁,ite_eq_left h₂,
    ite_eq_right hn,one_add_one_eq_two,sub_zero,bill] at hp
  have h₃ := h.rows _ _ _ h₂ hn
  have h₄ := h.cols _ _ _ h₁ hn
  have ha : 0 ≤ 1-z := by linarith [h.small]
  linarith only [hp,mul_le_mul_of_nonneg_left (add_le_add hr hc) ha,
    mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) h.pos.le,
    mul_lt_mul_of_pos_left h.small h.pos]

open scoped Classical

def rowSet (f : X → Y → Bool) (b : Bool) (T : Potential X Y) (z : ℝ) (x : X) (y : Y) :=
  univ.filter fun x' => f x' y = b ∧ rowGap T z x x' y ≤ z/4

def colSet (f : X → Y → Bool) (b : Bool) (T : Potential X Y) (z : ℝ) (x : X) (y : Y) :=
  univ.filter fun y' => f x y' = b ∧ colGap T z x y y' ≤ z/4

theorem Test.square (h : Test f b z T) (h₀ : f x y = b)
    (hr : m ≤ (rowSet f b T z x y).card) (hc : m ≤ (colSet f b T z x y).card) :
    Grid.HasSquare f m := by
  have he₁ : Fintype.card (Fin m) ≤ Fintype.card ↥(rowSet f b T z x y) := by simpa
  have he₂ : Fintype.card (Fin m) ≤ Fintype.card ↥(colSet f b T z x y) := by simpa
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le he₁
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le he₂
  refine ⟨b,l.trans ⟨Subtype.val,Subtype.val_injective⟩,r.trans ⟨Subtype.val,Subtype.val_injective⟩,
    fun i j => ?_⟩
  obtain ⟨h₁,hu⟩ := (mem_filter.mp (l i).property).2
  obtain ⟨h₂,hv⟩ := (mem_filter.mp (r j).property).2
  exact h.cross h₀ h₁ h₂ hu hv

end LogRank.Corners
