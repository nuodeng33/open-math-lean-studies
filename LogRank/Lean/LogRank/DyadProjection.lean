module

public import LogRank.SpreadFinite
public import Mathlib.GroupTheory.Coset.Card

/-! Information in a quotient of a finite abelian group. Passing to a
further quotient costs at most the logarithm of the added subgroup. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup G]

def project (U : AddSubgroup G) : G →+ G ⧸ U := QuotientAddGroup.mk' U

def size (U : AddSubgroup G) : ℝ := log (Nat.card U)

omit [Fintype G] in
theorem project_eq (U : AddSubgroup G) (x y : G) :
    project U x = project U y ↔ x-y ∈ U :=
  QuotientAddGroup.eq_iff_sub_mem

omit [Fintype G] in
theorem binary_quotient (ht : Binary G) (U : AddSubgroup G) : Binary (G ⧸ U) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective U y
  rw [← map_add,ht,map_zero]

omit [Fintype G] in
theorem project_twice (U : AddSubgroup G) (V : AddSubgroup (G ⧸ U)) (x y : G) :
    project (V.comap (project U)) x = project (V.comap (project U)) y ↔
      project V (project U x) = project V (project U y) := by
  rw [project_eq,project_eq,AddSubgroup.mem_comap,map_sub]

theorem size_comap (U : AddSubgroup G) (V : AddSubgroup (G ⧸ U)) :
    size (V.comap (project U)) ≤ size U + size V := by
  let q := project U
  have hs : Function.Surjective q := QuotientAddGroup.mk'_surjective U
  choose l hl using hs
  let W := V.comap q
  let e : W → U × V := fun z =>
    (⟨z.val-l (q z.val),(project_eq U _ _).mp (hl (q z.val)).symm⟩,⟨q z.val,z.property⟩)
  have hi : Function.Injective e := by
    intro x y he
    have hq : q x.val = q y.val := congrArg (fun t : U × V => t.2.val) he
    have hd : x.val-l (q x.val) = y.val-l (q y.val) :=
      congrArg (fun t : U × V => t.1.val) he
    rw [hq] at hd
    apply Subtype.ext
    simpa only [sub_add_cancel] using congrArg (· + l (q y.val)) hd
  have hc := Nat.card_le_card_of_injective e hi
  rw [Nat.card_prod] at hc
  have hu : 0 < (Nat.card U : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hv : 0 < (Nat.card V : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  unfold size
  rw [← log_mul hu.ne' hv.ne']
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast hc)

theorem size_nonneg (U : AddSubgroup G) : 0 ≤ size U :=
  log_nonneg (by exact_mod_cast (show 1 ≤ Nat.card U from Nat.card_pos))

end LogRank.Dyad
