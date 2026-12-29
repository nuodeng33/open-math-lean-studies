module

public import RankCompetition.TR05.JetCircuitRoutes

/-!
Nine short lists with an additional singleton or an entire block sent to a second row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
open Circuit Circuit.EqualRows

private def special5_5_7Rows : Layout (Fin 5) where
  s i := ((74275 : ℕ) >>> (4*i.val)) % 16
  extra i := ((16 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((0 : ℕ) >>> i.val) % 2 == 1
  main := rotation 5 1 (by decide)
  side i := ⟨((65536 : ℕ) >>> (4*i.val)) % 16 % 5,Nat.mod_lt _ (by decide)⟩

theorem special5_5_7 : Scheduled 5 7 5 11 := by
  refine ⟨Fin 5,inferInstance,special5_5_7Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def special7_7_10Rows : Layout (Fin 7) where
  s i := ((53687092 : ℕ) >>> (4*i.val)) % 16
  extra i := ((0 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((64 : ℕ) >>> i.val) % 2 == 1
  main := rotation 7 1 (by decide)
  side i := ⟨((33554432 : ℕ) >>> (4*i.val)) % 16 % 7,Nat.mod_lt _ (by decide)⟩

theorem special7_7_10 : Scheduled 7 10 7 22 := by
  refine ⟨Fin 7,inferInstance,special7_7_10Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def special7_7_11Rows : Layout (Fin 7) where
  s i := ((36910116 : ℕ) >>> (4*i.val)) % 16
  extra i := ((66 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((0 : ℕ) >>> i.val) % 2 == 1
  main := rotation 7 1 (by decide)
  side i := ⟨((67108944 : ℕ) >>> (4*i.val)) % 16 % 7,Nat.mod_lt _ (by decide)⟩

theorem special7_7_11 : Scheduled 7 11 7 23 := by
  refine ⟨Fin 7,inferInstance,special7_7_11Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def special8_8_10Rows : Layout (Fin 8) where
  s i := ((590558244 : ℕ) >>> (4*i.val)) % 16
  extra i := ((130 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((0 : ℕ) >>> i.val) % 2 == 1
  main := rotation 8 1 (by decide)
  side i := ⟨((1073741904 : ℕ) >>> (4*i.val)) % 16 % 8,Nat.mod_lt _ (by decide)⟩

theorem special8_8_10 : Scheduled 8 10 8 26 := by
  refine ⟨Fin 8,inferInstance,special8_8_10Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def special9_9_14Rows : Layout (Fin 9) where
  s i := ((14030226501 : ℕ) >>> (4*i.val)) % 16
  extra i := ((256 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((0 : ℕ) >>> i.val) % 2 == 1
  main := rotation 9 1 (by decide)
  side i := ⟨((8589934592 : ℕ) >>> (4*i.val)) % 16 % 9,Nat.mod_lt _ (by decide)⟩

theorem special9_9_14 : Scheduled 9 14 9 37 := by
  refine ⟨Fin 9,inferInstance,special9_9_14Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def special10_10_13Rows : Layout (Fin 10) where
  s i := ((224483624005 : ℕ) >>> (4*i.val)) % 16
  extra i := ((512 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((0 : ℕ) >>> i.val) % 2 == 1
  main := rotation 10 1 (by decide)
  side i := ⟨((137438953472 : ℕ) >>> (4*i.val)) % 16 % 10,Nat.mod_lt _ (by decide)⟩

theorem special10_10_13 : Scheduled 10 13 10 41 := by
  refine ⟨Fin 10,inferInstance,special10_10_13Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def special9_9_10Rows : Layout (Fin 9) where
  s i := ((9700590660 : ℕ) >>> (4*i.val)) % 16
  extra i := ((64 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((7 : ℕ) >>> i.val) % 2 == 1
  main := rotation 9 1 (by decide)
  side i := ⟨((67110248 : ℕ) >>> (4*i.val)) % 16 % 9,Nat.mod_lt _ (by decide)⟩

theorem special9_9_10 : Scheduled 9 10 9 31 := by
  refine ⟨Fin 9,inferInstance,special9_9_10Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def special7_9_12Rows : Layout (Fin 7) where
  s i := ((53818676 : ℕ) >>> (4*i.val)) % 16
  extra i := ((67 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((0 : ℕ) >>> i.val) % 2 == 1
  main := rotation 7 1 (by decide)
  side i := ⟨((50331734 : ℕ) >>> (4*i.val)) % 16 % 7,Nat.mod_lt _ (by decide)⟩

theorem special7_9_12 : Scheduled 9 12 7 29 := by
  refine ⟨Fin 7,inferInstance,special7_9_12Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

private def special9_10_12Rows : Layout (Fin 9) where
  s i := ((9465775445 : ℕ) >>> (4*i.val)) % 16
  extra i := ((264 : ℕ) >>> i.val) % 2 == 1
  bypass i := ((7 : ℕ) >>> i.val) % 2 == 1
  main := rotation 9 1 (by decide)
  side i := ⟨((17179895160 : ℕ) >>> (4*i.val)) % 16 % 9,Nat.mod_lt _ (by decide)⟩

theorem special9_10_12 : Scheduled 10 12 9 37 := by
  refine ⟨Fin 9,inferInstance,special9_10_12Rows,Fintype.card_fin _,?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

def smallCase (a b c r : ℕ) : Bool :=
  (a==5 && b==7 && c==5 && r==11) ||
  (a==7 && b==10 && c==7 && r==22) ||
  (a==7 && b==11 && c==7 && r==23) ||
  (a==8 && b==10 && c==8 && r==26) ||
  (a==9 && b==14 && c==9 && r==37) ||
  (a==10 && b==13 && c==10 && r==41) ||
  (a==9 && b==10 && c==9 && r==31) ||
  (a==9 && b==12 && c==7 && r==29) ||
  (a==10 && b==12 && c==9 && r==37)

theorem selected (h : smallCase a b c r = true) : Scheduled a b c r := by
  simp only [smallCase,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
  all_goals obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  · exact special5_5_7
  · exact special7_7_10
  · exact special7_7_11
  · exact special8_8_10
  · exact special9_9_14
  · exact special10_10_13
  · exact special9_9_10
  · exact special7_9_12
  · exact special9_10_12

end RankCompetition.TR05.Jet.Triangle
