module

public import RankCompetition.TR05.JetTwinRelay

/-!
Four small allocations. The 6 × 10 × 10 case reuses the secondary diagonal pivots.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}
namespace Check

private def row6_7 : Layout (Fin 6) where
  s i := (2302754 >>> (4*i.val)) % 16
  extra i := ((3 : ℕ) >>> i.val) % 2 == 1
  bypass _ := false
  main := rotation 6 1 (by decide)
  side i := ⟨((53 : ℕ) >>> (4*i.val)) % 16 % 6,Nat.mod_lt _ (by decide)⟩

theorem solve6_7 : Scheduled 7 7 6 16 := by
  refine ⟨Fin 6,inferInstance,row6_7,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · intro i; simp [row6_7]
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def row6_8 : Layout (Fin 6) where
  s i := (2306868 >>> (4*i.val)) % 16
  extra i := ((32 : ℕ) >>> i.val) % 2 == 1
  bypass _ := false
  main := rotation 6 1 (by decide)
  side i := ⟨((2097152 : ℕ) >>> (4*i.val)) % 16 % 6,Nat.mod_lt _ (by decide)⟩

theorem solve6_8 : Scheduled 8 8 6 19 := by
  refine ⟨Fin 6,inferInstance,row6_8,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · intro i; simp [row6_8]
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def row6_10 : Layout (Fin 6) where
  s i := (3359812 >>> (4*i.val)) % 16
  extra i := ((49 : ℕ) >>> i.val) % 2 == 1
  bypass _ := false
  main := rotation 6 1 (by decide)
  side i := ⟨((2293765 : ℕ) >>> (4*i.val)) % 16 % 6,Nat.mod_lt _ (by decide)⟩

theorem solve6_10 : Scheduled 10 10 6 25 := by
  refine ⟨Fin 6,inferInstance,row6_10,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · intro i; simp [row6_10]
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def row9_11 : Layout (Fin 9) where
  s i := (14030226501 >>> (4*i.val)) % 16
  extra i := ((256 : ℕ) >>> i.val) % 2 == 1
  bypass _ := false
  main := rotation 9 1 (by decide)
  side i := ⟨((8589934592 : ℕ) >>> (4*i.val)) % 16 % 9,Nat.mod_lt _ (by decide)⟩

theorem solve9_11 : Scheduled 11 11 9 37 := by
  refine ⟨Fin 9,inferInstance,row9_11,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · intro i; simp [row9_11]
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

end Check

end RankCompetition.TR05.Jet.Twin
