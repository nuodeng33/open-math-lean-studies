module

public import RankCompetition.NR01.TransferThirtyTags

/-! Changing the origin or reversing the circular ordering
preserves the slack identity and the chosen base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {i j : Site}

lemma value_reflect (t : Site) : value (1-t) = value t := by
  have he : (1-t).val + t.val = 1 ∨ (1-t).val + t.val = 31 := by
    rw [Fin.val_sub]
    change (30-t.val+1)%30 + t.val = 1 ∨ (30-t.val+1)%30 + t.val = 31
    omega
  unfold value slack entry
  rw [show (0:Site).val = 0 by rfl]
  push_cast
  rw [← cos_neg ((1-2*(t.val:ℝ))*theta 30)]
  rcases he with h|h
  · have hf : ((1-t).val:ℝ)+t.val = 1 := by exact_mod_cast h
    rw [show (1-2*((1-t).val:ℝ))*theta 30 =
      -((1-2*(t.val:ℝ))*theta 30) by linear_combination -2*theta 30*hf]
  have hf : ((1-t).val:ℝ)+t.val = 31 := by exact_mod_cast h
  have ht : (1-2*((1-t).val:ℝ))*theta 30 =
      -((1-2*(t.val:ℝ))*theta 30) - 2*π := by
    linear_combination -2*theta 30*hf - 2*full_turn (by decide : 0 < 30)
  rw [ht,cos_sub_two_pi]

def Side.reflect (A : Side) (t : Site) : Side where
  val i := A.val (t-i)
  nn i := A.nn (t-i)
  card i := A.card (t-i)
  inj := fun _ _ he => by simpa using congrArg (fun k => t-k) (A.inj he)
  pivot := by
    intro i l hl
    obtain ⟨j,hj,hh⟩ := A.pivot (t-i) l hl
    refine ⟨t-j,by simpa using hj,fun k hk => ?_⟩
    rw [← hh (t-k) hk]
    simp

def System.reflect (F : System) : System where
  X := F.X.reflect 0
  Y := F.Y.reflect 1
  matrix i j := by
    change ∑ l, F.X.val (0-i) l * F.Y.val (1-j) l = _
    rw [F.matrix,show 0-i+(1-j) = 1-(i+j) by abel,value_reflect]

namespace Block

variable (P : Block F)

def move (hi : i ∈ P.C) : Block (F.slide i) where
  base := P.base
  size := P.size
  origin := mem_common.mpr (show P.base ⊆ F.X.mask (0+i) by
    rw [zero_add];exact mem_common.mp hi)
  many := by
    have hs : (P.C.image fun j => j-i) ⊆ common (F.slide i).X P.base := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      apply mem_common.mpr
      change P.base ⊆ F.X.mask (k-i+i)
      rw [sub_add_cancel]
      exact mem_common.mp hk
    exact P.many.trans ((le_of_eq (card_image_of_injective _ (show Function.Injective (fun k : Site => k-i) by intro a b h;simpa using h)).symm).trans
      (card_le_card hs))

def reflect : Block F.reflect where
  base := P.base
  size := P.size
  origin := mem_common.mpr (show P.base ⊆ F.X.mask (0-0) by
    rw [sub_self];exact mem_common.mp P.zero)
  many := by
    have hs : (P.C.image fun j => 0-j) ⊆ common F.reflect.X P.base := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      apply mem_common.mpr
      change P.base ⊆ F.X.mask (0-(0-k))
      rw [sub_sub_cancel]
      exact mem_common.mp hk
    exact P.many.trans ((le_of_eq (card_image_of_injective _ (show Function.Injective (fun k : Site => 0-k) by intro a b h;simpa using h)).symm).trans
      (card_le_card hs))

lemma move_c (hi : i ∈ P.C) : j ∈ (P.move hi).C ↔ j+i ∈ P.C := by
  rw [mem_common,mem_common];rfl

lemma move_d (hi : i ∈ P.C) : j ∈ (P.move hi).D ↔ j-i ∈ P.D := by
  rw [mem_away,mem_away,sub_eq_add_neg];rfl

lemma reflect_c : j ∈ P.reflect.C ↔ 0-j ∈ P.C := by
  rw [mem_common,mem_common];rfl

lemma reflect_d : j ∈ P.reflect.D ↔ 1-j ∈ P.D := by
  rw [mem_away,mem_away];rfl

end Block

end RankCompetition.NR01.Odd.Thirty
