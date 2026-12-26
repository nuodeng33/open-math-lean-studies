module

public import RankCompetition.TR05.Cube

/-!
Dimensions of spans indexed by a finite list of binary masks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

theorem fixed_range (d : ℕ) (l : List ℕ) :
    fixed d l = Submodule.span ℝ (Set.range (fun i : ↥l.toFinset => vertex d i.val)) := by
  unfold fixed
  congr 1
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,List.mem_toFinset.mpr hi⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,List.mem_toFinset.mp i.property,rfl⟩

theorem fixed_le (d : ℕ) (l : List ℕ) : finrank ℝ (fixed d l) ≤ l.length := by
  rw [fixed_range]
  refine le_trans (finrank_range_le_card (R:=ℝ) _) ?_
  rw [Fintype.card_coe]
  exact List.toFinset_card_le l

theorem bits_inj {a b : ℕ} (ha : a < 2^d) (hb : b < 2^d)
    (h : binary d a = binary d b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · apply Bool.eq_iff_iff.mpr
    rw [← show (⟨i,hi⟩ : Fin d) ∈ binary d a ↔ a.testBit i from in_binary ..,h]
    exact in_binary b ⟨i,hi⟩
  have he : (2:ℕ)^d ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le he),Nat.testBit_lt_two_pow (hb.trans_le he)]

theorem fixed_eq {l : List ℕ} (hn : l.Nodup) (hb : ∀ i ∈ l, i < 2^d) :
    finrank ℝ (fixed d l) = l.length := by
  let b := fun i : ↥l.toFinset => binary d i.val
  have hi : Function.Injective b := fun i j hij =>
    Subtype.ext (bits_inj (hb i (List.mem_toFinset.mp i.property))
      (hb j (List.mem_toFinset.mp j.property)) hij)
  rw [fixed_range]
  exact (finrank_span_eq_card (corner_independent.comp b hi)).trans
    ((Fintype.card_coe _).trans (List.toFinset_card_of_nodup hn))

end RankCompetition.TR05.Binary
