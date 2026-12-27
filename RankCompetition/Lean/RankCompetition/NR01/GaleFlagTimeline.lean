module

public import RankCompetition.NR01.GaleFlagOrder

/-!
# Singleton intersections in the alternating sequence
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

namespace Cycle

variable {L : ℕ} [NeZero L] (C : Cycle V W u v b c L) {i j p q : Fin L} {k : Fin 9}

omit [NeZero L] in
theorem delta (i j : Fin L) :
    (j-i).val = if i.val ≤ j.val then j.val - i.val else L-i.val+j.val := by
  rw [Fin.val_sub]
  split
  · rw [show L-i.val+j.val=L+(j.val-i.val) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem circular_four
    (ho : (i < j ∧ j ≤ p ∧ p < q) ∨ (j ≤ p ∧ p < q ∧ q < i) ∨
      (p < q ∧ q < i ∧ i < j) ∨ (q < i ∧ i < j ∧ j ≤ p))
    (h : support (C.X i).val ∩ support (C.Y p).val = {k})
    (h' : support (C.X j).val ∩ support (C.Y q).val = {k}) : False := by
  have hg : 0 < (j-i).val ∧ (j-i).val ≤ (p-i).val ∧ (p-i).val < (q-i).val := by
    rw [delta i j,delta i p,delta i q]
    split_ifs <;> omega
  exact C.noncross hg.1 hg.2.1 hg.2.2 h h'

def halfIndex (L : ℕ) [NeZero L] (a : ℕ) : Fin L := ⟨(a/2)%L,Nat.mod_lt _ (NeZero.pos L)⟩

theorem half_lt {a : ℕ} (ha : a < 2*L) : (halfIndex L a).val = a/2 :=
  Nat.mod_eq_of_lt (by omega)

def position (a : ℕ) : Finset (Fin 9) :=
  if a%2 = 0 then support (C.X (halfIndex L a)).val else support (C.Y (halfIndex L a)).val

theorem separated {a b' c' d : ℕ}
    (hab : a < b') (hbc : b' < c') (hcd : c' < d) (hd : d < 2*L)
    (hac : a%2 ≠ c'%2) (hbd : b'%2 ≠ d%2)
    (h : C.position a ∩ C.position c' = {k})
    (h' : C.position b' ∩ C.position d = {k}) : False := by
  have ha := half_lt (show a < 2*L by omega)
  have hb := half_lt (show b' < 2*L by omega)
  have hc := half_lt (show c' < 2*L by omega)
  have hd' := half_lt hd
  unfold position at h h'
  by_cases e : a%2 = 0 <;> by_cases f : b'%2 = 0
  · rw [ite_eq_left e,ite_eq_right (by omega : c'%2 ≠ 0)] at h
    rw [ite_eq_left f,ite_eq_right (by omega : d%2 ≠ 0)] at h'
    exact C.circular_four (Or.inl (by omega)) h h'
  · rw [ite_eq_left e,ite_eq_right (by omega : c'%2 ≠ 0)] at h
    rw [ite_eq_right f,ite_eq_left (by omega : d%2 = 0),inter_comm] at h'
    exact C.circular_four (Or.inr (Or.inl (by omega))) h' h
  · rw [ite_eq_right e,ite_eq_left (by omega : c'%2 = 0),inter_comm] at h
    rw [ite_eq_left f,ite_eq_right (by omega : d%2 ≠ 0)] at h'
    exact C.circular_four (Or.inr (Or.inr (Or.inr (by omega)))) h' h
  rw [ite_eq_right e,ite_eq_left (by omega : c'%2 = 0),inter_comm] at h
  rw [ite_eq_right f,ite_eq_left (by omega : d%2 = 0),inter_comm] at h'
  exact C.circular_four (Or.inr (Or.inr (Or.inl (by omega)))) h h'

end Cycle


end RankCompetition.NR01.Gale.Flag
