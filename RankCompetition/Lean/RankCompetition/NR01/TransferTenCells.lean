module

public import RankCompetition.NR01.TransferTenThreshold
public import RankCompetition.NR01.TransferTenFastAudit
public import RankCompetition.NR01.TransferTenMatch
public import RankCompetition.NR01.TransferTenMarked

/-! Each support in a row represents the complement of the
corresponding active set. Read masks as finite sets with
the original thirty position indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

abbrev Ix := Fin 30

def family (p : ℕ) (S : Finset Ix) : NineSets := S.image (maskCell p)

structure Board (p : ℕ) : Prop where
  small : p < 139
  inj : Function.Injective (maskCell p)
  uniform : Simple (family p univ)
  twice : ∀ T : Atom, T.card = 4 → 0 < (hits (family p univ) T).card →
    (hits (family p univ) T).card = 2

variable {p i j k : ℕ} {A B : Atom} {S : Finset Ix}

lemma Board.complete (h : Board p) (a : Ix) : (maskCell p a).card = 5 :=
  h.uniform.1 _ (mem_image_of_mem _ (mem_univ a))

lemma Board.sub (h : Board p) (S : Finset Ix) : Simple (family p S) :=
  h.uniform.sub (by rw [family,family];exact image_mono _ (subset_univ _))

lemma ids_mem (i : ℕ) : i ∈ ids ↔ i < 30 := List.mem_range

lemma all_ids (i : Ix) : i.val ∈ ids := (ids_mem _).mpr i.isLt

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
lemma field_read (hp : p < 139) (i : Ix) :
    Fast.core (Fast.fields p) i.val = (Nine.tile p i.val ^^^ 511) := by
  have he : (List.range 139).all (fun p => ids.all (fun i =>
      Fast.core (Fast.fields p) i == (Nine.tile p i ^^^ 511))) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp he p (List.mem_range.mpr hp))
    _ (all_ids i))

lemma cell_code (hp : p < 139) (i : Ix) :
    Fast.core (Fast.fields p) i.val = code (maskCell p i) := by
  have hl : Fast.core (Fast.fields p) i.val < 2^9 := Nat.mod_lt _ (by decide)
  apply bits_eq hl (code_lt _)
  intro j hj
  rw [field_read hp,Bool.eq_iff_iff,Nat.testBit_xor]
  have ht : (511:ℕ).testBit j = true := by
    rw [show 511 = (2:ℕ)^9-1 by decide,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  let z : Fin 9 := ⟨j,hj⟩
  rw [ht]
  change _ ↔ (code (maskCell p i)).testBit z.val = true
  rw [test_code,maskCell,mem_filter]
  simp [z]

lemma code_meet (A B : Atom) : code (A ∩ B) = code A &&& code B := by
  apply bits_eq (code_lt _) (Nat.and_le_left.trans_lt (code_lt _))
  intro j hj
  let z : Fin 9 := ⟨j,hj⟩
  change (code (A ∩ B)).testBit z.val = (code A &&& code B).testBit z.val
  rw [Nat.testBit_and,Bool.eq_iff_iff,Bool.and_eq_true,test_code,test_code,test_code,mem_inter]

lemma code_inv (A : Atom) : code Aᶜ = (code A ^^^ 511) := by
  apply bits_eq (code_lt _) (Nat.xor_lt_two_pow (code_lt _) (by decide))
  intro j hj
  let z : Fin 9 := ⟨j,hj⟩
  have ht : (511:ℕ).testBit j = true := by
    rw [show 511 = (2:ℕ)^9-1 by decide,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  rw [Nat.testBit_xor,ht]
  change (code Aᶜ).testBit z.val = ((code A).testBit z.val ^^ true)
  rw [Bool.eq_iff_iff,test_code]
  simp
  rw [Bool.eq_false_iff]
  exact not_congr (test_code _ _).symm

lemma code_sub : sub (code A) (code B) ↔ A ⊆ B := by
  rw [sub,beq_iff_eq,← code_meet,code_inj.eq_iff,inter_eq_left]

lemma code_four (A : Atom) :
    Nine.MoveOps.fives.testBit (code A ^^^ 511) = true ↔ A.card = 4 := by
  rw [← code_inv,Nine.MoveOps.fives_test (code_lt _),Nine.MoveOps.count_bits,
    card_compl,Fintype.card_fin]
  omega

lemma linked_iff (hp : p < 139) (a b : Ix) :
    linked (Fast.fields p) a.val b.val = true ↔ Adj (maskCell p a) (maskCell p b) := by
  unfold linked
  rw [cell_code hp,cell_code hp,← code_meet]
  exact code_four _

lemma faces_iff (hp : p < 139) (a : Ix) :
    a.val ∈ faces (Fast.fields p) (code A) ↔ A ⊆ maskCell p a := by
  rw [faces,List.mem_filter,cell_code hp,code_sub,and_iff_right (all_ids _)]
end RankCompetition.NR01.Odd.Ten.Fast
