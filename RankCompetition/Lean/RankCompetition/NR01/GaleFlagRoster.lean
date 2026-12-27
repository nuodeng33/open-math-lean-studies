module

public import RankCompetition.NR01.GaleFlagTerminal
public import RankCompetition.NR01.TransferNineTable

/-!
# Reading the alternating support word from one row of the nine-label roster
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {n L : ℕ} [NeZero L] {p : Pair n 9}

theorem complementary_face {X X' Y : Face} (hx : X.card = 4) (hx' : X'.card = 4)
    (hy : Y.card = 4) (hne : X ≠ X') (d : Disjoint X Y) (d' : Disjoint X' Y) :
    Y = (X ∪ X')ᶜ := by
  have hlt : 4 < (X ∪ X').card := by
    rw [← hx]
    apply card_lt_card
    exact ⟨subset_union_left,fun h => hne (eq_of_subset_of_card_le
      (subset_union_right.trans h) (hx.trans hx'.symm).le).symm⟩
  apply eq_of_subset_of_card_le
  · intro k hk
    apply mem_compl.mpr
    intro he
    exact (mem_union.mp he).elim (fun h => disjoint_left.mp d h hk)
      (fun h => disjoint_left.mp d' h hk)
  rw [card_compl,Fintype.card_fin,hy]
  omega

namespace Picture

variable (P : Picture p) (C : Cycle P.lhs P.rhs P.u P.v P.b P.c L)

include P C in
theorem size_le : n ≤ L := by
  obtain ⟨_,_,f,_,_,_⟩ := mark_slots C P.cols P.rows 0
  exact Minor.size (f:=f)

theorem dual_face (hn : 25 ≤ n) (i : Fin L) :
    support (C.Y i).val = (support (C.X i).val ∪ support (C.X (i+1)).val)ᶜ := by
  have hL : 3 ≤ L := le_trans (le_trans (by decide : 3 ≤ 25) hn) (P.size_le C)
  have hne : support (C.X i).val ≠ support (C.X (i+1)).val :=
    (support_inj _ _).ne (C.injX.ne (Cubic.cyclic_step hL i).1)
  exact complementary_face (P.anchor.support_card P.gen P.rank _)
    (P.anchor.support_card P.gen P.rank _) (P.other.support_card P.gen' P.rank' _) hne
    ((C.touch _ _).mpr (.inl rfl)) ((C.touch _ _).mpr (.inr rfl))

theorem dual_code (hn : 25 ≤ n) (π : Equiv.Perm (Fin 9)) (i : Fin L) :
    Nine.supportCode π (C.Y i) =
      dualMask (Nine.supportCode π (C.X i)) (Nine.supportCode π (C.X (i+1))) := by
  have hl : dualMask (Nine.supportCode π (C.X i)) (Nine.supportCode π (C.X (i+1))) < 2^9 :=
    Nat.xor_lt_two_pow (Nat.or_lt_two_pow (Nine.support_lt _ _) (Nine.support_lt _ _)) (by decide)
  apply Bits.bits_eq (w:=9) (Nine.support_lt _ _) hl
  intro j hj
  obtain ⟨k,hk⟩ := π.surjective (⟨j,hj⟩ : Fin 9)
  have he : (π k).val = j := congrArg Fin.val hk
  rw [← he,Bool.eq_iff_iff,← in_unpack,← in_unpack,unpack_dualMask,mem_compl,mem_union,
    in_unpack,in_unpack,in_unpack,Nine.support_bit,Nine.support_bit,Nine.support_bit,
    ← mem_support,← mem_support,← mem_support,P.dual_face C hn,mem_compl,mem_union]

theorem row_index (hn : 25 ≤ n) :
    ∃ (π : Equiv.Perm (Fin 9)) (d : Fin 276) (e : Fin L ↪ Fin (Nine.row d).length),
      (∀ i, (Nine.row d).get (e i) = Nine.supportCode π (C.X i)) ∧
      (∀ i, dualMask ((Nine.row d).get (e i)) ((Nine.row d).get (e (i+1))) =
        Nine.supportCode π (C.Y i)) := by
  have hc : 25 ≤ Fintype.card (Seats P.lhs P.u P.b) := by
    have h := Fintype.card_le_of_injective C.X C.injX
    rw [Fintype.card_fin] at h
    exact hn.trans ((P.size_le C).trans h)
  obtain ⟨π,d,f,_,hf⟩ := Nine.generic_index (P.anchor.generic P.gen) P.anchor.no_ray
    (P.anchor.dim P.rank) hc
  let e : Fin L ↪ Fin (Nine.row d).length := ⟨f ∘ C.X,f.injective.comp C.injX⟩
  have he : ∀ i, (Nine.row d).get (e i) = Nine.supportCode π (C.X i) := fun i => hf (C.X i)
  exact ⟨π,d,e,he,fun i => by rw [he,he,P.dual_code C hn]⟩

end Picture


end RankCompetition.NR01.Gale.Flag
