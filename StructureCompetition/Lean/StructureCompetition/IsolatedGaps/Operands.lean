module

public import StructureCompetition.IsolatedGaps.Window

/-! The only possible old operand degrees, including after an extension from degree thirty-two. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

structure Base (P : Prefix) (B : Reg) (h : ℕ) : Prop where
  steps : 5 ≤ h
  contains : P.V ≤ B
  bound : bounded B (4*h-8)
  twelve : ∀ p ∈ B, p.natDegree = 12 → p ∈ P.V
  no_pair : ∀ p ∈ B, ∀ q ∈ B, p.natDegree + q.natDegree ≠ 4*(h+3)

variable {P : Prefix} {B : Reg} {p q Y Z : ℝ[X]} {h : ℕ}

lemma twelve_old (P : Prefix) (l : Level) (hp : p ∈ old P l) (he : p.natDegree = 12) :
    p ∈ P.V := by
  have h₅ (hm : p ∈ old P .six) : p ∈ P.V :=
    (high_augment (bounded_V P) (p := twenty P)
      (by rw [(twenty_block P).degree];decide) hm).resolve_right
      (by rw [he,(twenty_block P).degree];decide)
  have h₆ (hm : p ∈ old P .seven) : p ∈ P.V :=
    h₅ ((high_augment (old_bounded P .six) (p := square P)
      (by rw [(square_block P).degree];decide) hm).resolve_right
      (by rw [he,(square_block P).degree];decide))
  cases l
  · exact h₅ hp
  · exact h₆ hp
  exact h₆ ((high_augment (old_bounded P .seven) (p := fortyFour P)
      (by rw [(fortyFour_block P).degree];decide) hp).resolve_right
      (by rw [he,(fortyFour_block P).degree];decide))

theorem starting_base (P : Prefix) (l : Level) (hl : l ≠ .eight) :
    Base P (old P l) l.height where
  steps := by cases l <;> decide
  contains := old_V _ _
  bound := bounded_mono (old_bounded P l) (by have := cap_gap l; unfold Level.degree at *;omega)
  twelve _ hp he := twelve_old P l hp he
  no_pair p hp q hq := by
    have h₁ := old_bounded P l _ hp
    have h₂ := old_bounded P l _ hq
    have hle : 2 * cap l < 4*(l.height+3) := by cases l <;> first | decide | contradiction
    omega

theorem continued_base (P : Prefix) (hy : Y.natDegree = 32) :
    Base P (augment (old P .six) Y) Level.seven.height := by
  have hb : bounded (old P .six) 20 := old_bounded _ _
  have hu (p : ℝ[X]) (hp : p ∈ augment (old P .six) Y) :
      p ∈ old P .six ∨ p.natDegree = 32 := by
    rw [← hy]
    exact high_augment hb (by omega) hp
  refine ⟨by decide,(old_V _ _).trans le_sup_left,bounded_augment
    (bounded_mono hb (by decide)) (by rw [hy];decide),?_,?_⟩
  · intro p hp hd
    exact twelve_old P .six ((hu p hp).resolve_right (by omega)) hd
  intro p hp q hq
  have hh (u : ℝ[X]) (ht : u ∈ augment (old P .six) Y) :
      u.natDegree ≤ 20 ∨ u.natDegree = 32 := (hu _ ht).imp_left (hb _)
  change p.natDegree + q.natDegree ≠ 56
  have := hh p hp
  have := hh q hq
  omega

lemma Base.space_bound (r : Base P B h) (hy : MonicBlock h Y) :
    bounded (augment B Y) (4*h) :=
  bounded_augment (bounded_mono r.bound (Nat.sub_le _ _)) hy.degree.le

lemma Base.space_dichotomy (r : Base P B h) (hy : MonicBlock h Y)
    (hp : p ∈ augment B Y) : p ∈ B ∨ p.natDegree = 4*h := by
  have := r.steps
  rw [← hy.degree]
  exact high_augment r.bound (by rw [hy.degree];omega) hp

lemma Base.space_twelve (r : Base P B h) (hy : MonicBlock h Y)
    (hp : p ∈ augment B Y) (hd : p.natDegree = 12) : p ∈ P.V :=
  r.twelve p ((r.space_dichotomy hy hp).resolve_right (by have := r.steps;omega)) hd

theorem Base.pairs (r : Base P B h) (hy : MonicBlock h Y)
    (hp : p ∈ augment B Y) (hq : q ∈ augment B Y) (hd : (p*q).natDegree = 4*(h+3)) :
    p.natDegree = 4*h ∧ q.natDegree = 12 ∨ q.natDegree = 4*h ∧ p.natDegree = 12 := by
  have ha := product_natDegree (p := p) (q := q) (by omega)
  rcases r.space_dichotomy hy hp with ho|ho
  · rcases r.space_dichotomy hy hq with hw|hw
    · exact False.elim (r.no_pair p ho q hw (ha.symm.trans hd))
    omega
  omega

end

end StructureCompetition.IsolatedGaps
