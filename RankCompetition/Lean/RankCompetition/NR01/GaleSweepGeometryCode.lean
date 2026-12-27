module

public import RankCompetition.NR01.GaleSweepGeometry
public import RankCompetition.NR01.GaleFlagRoster

/-! A fixed identification of the whole vertex set with a row
provides indices for every traversal of the incident seats. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Sweep

open RankCompetition.NR01.Odd RankCompetition.NR01.Gale.Flag

namespace Geometry

variable {n L : ℕ} [NeZero L] {q : Pair n 9} {P : Picture q} {p : Fin 276}

structure Chart (P : Picture q) (p : Fin 276) where
  π : Equiv.Perm (Fin 9)
  f : Seats P.lhs P.u P.b ≃ Fin (Nine.row p).length
  valid : ∀ x, (Nine.row p).get (f x) = Nine.supportCode π x

theorem chart_exists (P : Picture q) (C : Cycle P.lhs P.rhs P.u P.v P.b P.c L) (hn : 25 ≤ n) :
    ∃ p, Nonempty (Chart P p) := by
  have hc : 25 ≤ Fintype.card (Seats P.lhs P.u P.b) := by
    have h := Fintype.card_le_of_injective C.X C.injX
    rw [Fintype.card_fin] at h
    exact hn.trans ((P.size_le C).trans h)
  obtain ⟨π,d,f,_,hf⟩ := Nine.generic_index (P.anchor.generic P.gen) P.anchor.no_ray
    (P.anchor.dim P.rank) hc
  exact ⟨d,⟨⟨π,f,hf⟩⟩⟩

lemma code_union (a b : Finset (Fin 9)) :
    Nine.code (a ∪ b) = Nine.code a ||| Nine.code b := by
  apply Bits.bits_eq (w:=9) (Nine.code_lt _) (Nat.or_lt_two_pow (Nine.code_lt _) (Nine.code_lt _))
  intro k hk
  let j : Fin 9 := ⟨k,hk⟩
  change (Nine.code (a ∪ b)).testBit j.val = (Nine.code a ||| Nine.code b).testBit j.val
  rw [Bool.eq_iff_iff,Nat.testBit_or,Bool.or_eq_true,Nine.test_code,Nine.test_code,
    Nine.test_code,mem_union]

namespace Chart

variable (D : Chart P p) (C : Cycle P.lhs P.rhs P.u P.v P.b P.c L)

theorem represents : Nine.Represents (tangent P.lhs P.u) P.b D.π (Nine.row p) := by
  intro m
  rw [List.mem_iff_get]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨x,rfl⟩ := D.f.surjective i
    exact ⟨x,(D.valid x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨D.f x,D.valid x⟩

def path (i : ℕ) : ℕ := (D.f (C.X (slot L i))).val

def edge (i : Fin L) : ℕ :=
  Nine.supportCode D.π (C.X i) ||| Nine.supportCode D.π (C.X (i+1))

lemma tile_path (i : ℕ) :
    (board p).tile (D.path C i) = Nine.supportCode D.π (C.X (slot L i)) :=
  (Nine.tile_eq p _).trans (D.valid _)

lemma union_path (i : ℕ) :
    united (board p) (D.path C i) (D.path C (i+1)) = D.edge C (slot L i) := by
  rw [united,D.tile_path,D.tile_path,slot_succ,edge]

lemma edge_lt (i : Fin L) : D.edge C i < 512 :=
  Nat.or_lt_two_pow (n := 9) (Nine.support_lt _ _) (Nine.support_lt _ _)

lemma edge_five (hn : 25 ≤ n) (i : Fin L) :
    ∃ s : Finset (Fin 9), s.card = 5 ∧ Nine.code s = D.edge C i := by
  have he := P.other.support_card P.gen' P.rank' (C.Y i)
  rw [P.dual_face C hn,card_compl,Fintype.card_fin] at he
  refine ⟨(support (C.X i).val ∪ support (C.X (i+1)).val).image D.π,?_,?_⟩
  · rw [card_image_of_injective _ D.π.injective]
    omega
  rw [image_union,code_union]
  rfl

lemma step (hn : 25 ≤ n) (i : ℕ) :
    ∃ k < 5, (board p).move (D.path C i) k = D.path C (i+1) := by
  apply Nine.moves_complete p (D.f (C.X (slot L i))) (D.f (C.X (slot L (i+1))))
  obtain ⟨s,hs,he⟩ := D.edge_five C hn (slot L i)
  exact ⟨s,hs,he.trans (D.union_path C i).symm⟩

end Chart
end Geometry

end RankCompetition.NR01.Gale.Sweep
