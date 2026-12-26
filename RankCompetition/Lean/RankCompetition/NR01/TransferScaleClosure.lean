module

public import RankCompetition.NR01.TransferScaleLength

/-! A support-only closure procedure for identifying entries
of individual rank-one summands. Use one subtraction in a
cell or complete a rectangle with a known nonzero pivot. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

abbrev Table (n r : ℕ) := Fin n → Fin r → Fin n → ℝ
abbrev Pattern (n r : ℕ) := Fin n → Fin r → Fin n → Prop

variable {n r : ℕ}

inductive Known (P : Pattern n r) : Fin n → Fin r → Fin n → Prop
  | absent {i l j} (h : ¬P i l j) : Known P i l j
  | fill {i l j} (h : ∀ m, m ≠ l → Known P i m j) : Known P i l j
  | ratio {i l j a b} (h : P a l b) (x : Known P i l b)
    (y : Known P a l b) (z : Known P a l j) : Known P i l j

structure Entries (X : Table n r) : Prop where
  total : ∀ i j, ∑ l, X i l j = 2*cos (theta n)*slack n i j
  rank : ∀ i l j a b, X i l j*X a l b = X i l b*X a l j

def pattern (X : Table n r) : Pattern n r := fun i l j => X i l j ≠ 0

def pieces (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) : Table n r :=
  fun i l j => 2*cos (theta n)*(U i l*V l j)

lemma entries {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) : Entries (pieces U V) := by
  refine ⟨fun i j => ?_,fun i l j a b => ?_⟩
  · rw [he,mul_sum]
    rfl
  unfold pieces
  ring

variable {X Y : Table n r} {i j : Fin n} {l : Fin r}

lemma Entries.remaining (hx : Entries X) (i l j) :
    X i l j = 2*cos (theta n)*slack n i j - ∑ m ∈ univ.erase l, X i m j := by
  rw [← hx.total]
  exact eq_sub_of_add_eq (add_sum_erase _ (fun m => X i m j) (mem_univ l))

lemma Known.unique (h : Known (pattern X) i l j) (hx : Entries X) (hy : Entries Y)
    (hs : ∀ i l j, Y i l j ≠ 0 → X i l j ≠ 0) : X i l j = Y i l j := by
  induction h with
  | @absent i l j h =>
    exact (not_not.mp h).trans (not_not.mp (fun he => h (hs i l j he))).symm
  | fill _ ih =>
    rw [hx.remaining,hy.remaining]
    congr 1
    exact sum_congr rfl (fun m hm => ih m (mem_erase.mp hm).1)
  | @ratio i l j a b hp _ _ _ ih₁ ih₂ ih₃ =>
    apply mul_right_cancel₀ (show X a l b ≠ 0 from hp)
    rw [hx.rank,ih₁,ih₂,ih₃,hy.rank]

end RankCompetition.NR01.Transfer.Scale
