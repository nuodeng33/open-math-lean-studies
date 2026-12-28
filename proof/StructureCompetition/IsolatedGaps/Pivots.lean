module

public import StructureCompetition.IsolatedGaps.Reduction

/-! All pivot sets and their exact representatives. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def rows : Level → Finset ℕ
  | .six => insert 20 (insert 12 (insert 8 baseRows))
  | .seven => insert 24 (insert 20 (insert 12 (insert 8 baseRows)))
  | .eight => insert 44 (insert 24 (insert 20 (insert 12 (insert 8 baseRows))))

variable (P : Prefix)

def clearV (p : ℝ[X]) := clearEarly (trim 8 P.H (trim 12 P.T p))

def strip : Level → ℝ[X] → ℝ[X]
  | .six => fun p => clearV P (trim 20 (twenty P) p)
  | .seven => fun p => clearV P (trim 20 (twenty P) (trim 24 (square P) p))
  | .eight => fun p => clearV P (trim 20 (twenty P)
      (trim 24 (square P) (trim 44 (fortyFour P) p)))

theorem clearV_rule : Rule P.V (insert 12 (insert 8 baseRows)) (clearV P) := by
  have h₈ := base_rule.extend (program_degree program_early) (by decide : 2^2 < 8)
    (degree_H P) P.octBlock.2
  exact h₈.extend (bounded_U P) (by decide : 8 < 12) (degree_T P) P.topBlock.2

theorem strip_rule (l : Level) : Rule (old P l) (rows l) (strip P l) := by
  have r₆ : Rule (old P .six) (rows .six) (strip P .six) :=
    (clearV_rule P).extend (bounded_V P) (by decide : 12 < 20)
      (twenty_block P).degree (twenty_block P).2
  have r₇ : Rule (old P .seven) (rows .seven) (strip P .seven) :=
    r₆.extend (old_bounded P .six) (by decide : cap .six < 24)
      (square_block P).degree (square_block P).2
  cases l
  · exact r₆
  · exact r₇
  exact r₇.extend (old_bounded P .seven) (by decide : cap .seven < 44)
    (fortyFour_block P).degree (fortyFour_block P).2

theorem rows_size (l : Level) : (rows l).card = l.budget+1 := by cases l <;> decide

lemma rows_bounded (l : Level) {i : ℕ} (h : i ∈ rows l) : i ≤ cap l := by
  cases l <;> simp only [rows,baseRows,Finset.mem_insert,Finset.mem_singleton,cap] at * <;> omega

lemma off_high {l : Level} {i : ℕ} (h : cap l < i) (c : ℝ) :
    Off (rows l) (C c * X^i) := by
  intro j hj
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right (ne_of_lt ((rows_bounded l hj).trans_lt h)),mul_zero]

def Bare (l : Level) (p : ℝ[X]) :=
  p.natDegree ≤ l.degree-4 ∧ Off (rows l) p

lemma strip_bare (l : Level) {p : ℝ[X]} (hp : p.natDegree ≤ l.degree-4) :
    Bare l (strip P l p) := by
  have hh := old_bounded P l _ ((strip_rule P l).difference p)
  have hl := cap_gap l
  refine ⟨?_,(strip_rule P l).cleared p⟩
  have h := natDegree_sub_le p (p-strip P l p)
  rw [sub_sub_cancel] at h
  exact h.trans (max_le hp (by omega))

lemma strip_high (l : Level) {i : ℕ} (hi : cap l < i) (p : ℝ[X]) :
    (strip P l p).coeff i = p.coeff i :=
  (strip_rule P l).above (old_bounded P l) hi p

lemma strip_fifth (l : Level) (p : ℝ[X]) :
    (strip P l p).coeff (l.degree-5) = p.coeff (l.degree-5) :=
  strip_high P l (by have := cap_gap l; omega) p

end

end StructureCompetition.IsolatedGaps
