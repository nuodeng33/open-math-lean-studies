module

public import RankCompetition.NR01.GaleSweepGeometrySigns

/-! A complete traversal reads the support of each opposite
seat from the two neighboring tiles. This identifies every
written word with the marked cycle used by the terminal test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Sweep

open RankCompetition.NR01.Odd RankCompetition.NR01.Gale.Flag

namespace Geometry.Chart

variable {n L : ℕ} [NeZero L] {q : Pair n 9} {P : Picture q} {p : Fin 276}
  (D : Chart P p) (C : Cycle P.lhs P.rhs P.u P.v P.b P.c L)

lemma terminal_word (hn : 25 ≤ n) {u : ℕ} (hu : Written (board p) L (D.path C) u) :
    ∀ h, Flag.witness u L h = false := by
  refine Flag.terminal P C hn D.π 0 u ?_ ?_
  · intro i
    rw [hu.1 _ i.isLt,D.tile_path,slot_of_fin,zero_add]
  intro i
  rw [hu.2 _ i.isLt,D.tile_path,D.tile_path,slot_succ,slot_of_fin,zero_add,P.dual_code C hn]

theorem route (hn : 25 ≤ n) : Route (board p) L (D.path C) where
  low := hn.trans (P.size_le C)
  high := by
    have h := Fintype.card_le_of_injective (D.f ∘ C.X) (D.f.injective.comp C.injX)
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact h
  valid i _ := (D.f (C.X (slot L i))).isLt
  inj i hi j hj h := by
    have he : slot L i = slot L j := C.injX (D.f.injective (Fin.ext h))
    have e := congrArg Fin.val he
    rw [slot_val,slot_val,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at e
    exact e
  final := by simp only [path,slot_self,slot_zero]
  go i _ := D.step C hn i
  carry i _ r := Geometry.carry p (D.path C i) (D.path C (i+1)) r
  signs i j k l r hij hjk hkl hl h₁ h₂ h₃ h₄ := by
    rw [lhs,D.union_path] at h₁ h₃
    rw [rhs,D.union_path] at h₂ h₄
    exact D.no_four C (slot_lt hij (by omega)) (slot_lt hjk (by omega)) (slot_lt hkl hl)
      r h₁ h₂ h₃ h₄
  endTest _ h := D.terminal_word C hn h

end Geometry.Chart

end RankCompetition.NR01.Gale.Sweep
