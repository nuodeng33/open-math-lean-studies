module

public import StructureCompetition.IsolatedGaps.Levels

/-! Centered monic products, their pivot degrees and the dimensions of all old spaces. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {i j : ℕ} {p q : ℝ[X]}

lemma multiply (hi : 0 < i) (hj : 0 < j) (hp : MonicBlock i p) (hq : MonicBlock j q) :
    MonicBlock (i+j) (p*q) := by
  refine ⟨aligned_mul hi hj hp.1 hq.1,?_⟩
  rw [Nat.mul_add,coeff_mul_add_eq_of_natDegree_le hp.degree.le hq.degree.le,
    hp.2,hq.2,one_mul]

variable (P : Prefix)

lemma twenty_block : MonicBlock 5 (twenty P) := by
  rw [twenty,show 5=3+2 by decide]
  exact multiply (by decide : 0 < 3) (by decide : 0 < 2) P.topBlock P.octBlock

lemma square_block : MonicBlock 6 (square P) := by
  rw [square,show 6=3+3 by decide]
  exact multiply (by decide : 0 < 3) (by decide : 0 < 3) P.topBlock P.topBlock

lemma fortyFour_block : MonicBlock 11 (fortyFour P) := by
  rw [fortyFour,show 11=6+5 by decide]
  exact multiply (by decide : 0 < 6) (by decide : 0 < 5) (square_block P) (twenty_block P)

theorem product_block (l : Level) : MonicBlock l.height (realProduct P l) := by
  cases l
  · change MonicBlock (5+3) (twenty P * P.T)
    exact multiply (by decide : 0 < 5) (by decide : 0 < 3) (twenty_block P) P.topBlock
  · change MonicBlock 11 (fortyFour P)
    exact fortyFour_block P
  change MonicBlock (11+3) (fortyFour P * P.T)
  exact multiply (by decide : 0 < 11) (by decide : 0 < 3) (fortyFour_block P) P.topBlock

def cap : Level → ℕ
  | .six => 20
  | .seven => 24
  | .eight => 44

lemma old_bounded (l : Level) : bounded (old P l) (cap l) := by
  have h₅ : bounded (old P .six) 20 :=
    bounded_augment (bounded_mono (bounded_V P) (by decide)) (twenty_block P).degree.le
  have h₆ : bounded (old P .seven) 24 :=
    bounded_augment (bounded_mono h₅ (by decide)) (square_block P).degree.le
  have h₇ : bounded (old P .eight) 44 :=
    bounded_augment (bounded_mono h₆ (by decide)) (fortyFour_block P).degree.le
  cases l
  · exact h₅
  · exact h₆
  exact h₇

theorem old_rank (l : Level) : finrank ℝ (old P l) = l.budget + 1 := by
  have h₅ : finrank ℝ (old P .six) = 7 := by
    have ht : twenty P ∉ P.V := above_bound (bounded_V P) (by rw [(twenty_block P).degree]; decide)
    rw [old,rank_augment ht,rank_V]
  have h₆ : finrank ℝ (old P .seven) = 8 :=
    rank_plane P (square_block P).degree (twenty_block P).degree
  cases l
  · exact h₅
  · exact h₆
  have he : fortyFour P ∉ old P .seven :=
    above_bound (old_bounded P .seven) (by rw [(fortyFour_block P).degree]; decide)
  have := program_finite (old_program P .seven)
  exact (rank_augment he).trans (by rw [h₆]; rfl)

theorem cap_gap (l : Level) : cap l + 8 ≤ l.degree := by cases l <;> decide

theorem state_rank {l : Level} {Y : ℝ[X]} (hy : Y.natDegree = l.degree) :
    finrank ℝ (augment (old P l) Y) = l.budget + 2 := by
  have := program_finite (old_program P l)
  have h := cap_gap l
  have he : Y ∉ old P l := above_bound (old_bounded P l) (by omega)
  rw [rank_augment he,old_rank]

end

end StructureCompetition.IsolatedGaps
