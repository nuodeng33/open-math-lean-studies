module

public import LogRank.AbundantSplit

/-! Remove heavily erased columns once, then protect the fraction of remaining labels throughout every step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype X] [Fintype Y] {V : Finset Y}

def Intact (E : Matrix X Y ℝ) (t : ℕ) (V : Finset Y) :=
  ∀ y ∈ V, 64*t*(Sparse.colSupport E y).card ≤ Fintype.card X

theorem first (h : 128*t*nnz E ≤ Fintype.card X*Fintype.card Y) :
    ∃ V : Finset Y, Fintype.card Y ≤ 2*V.card ∧ Intact E t V := by
  rw [Sparse.nnz_cols,mul_comm (Fintype.card X)] at h
  obtain ⟨V,hv,hh⟩ := Sparse.half (fun y => (Sparse.colSupport E y).card) h
  refine ⟨V,hv,fun y hy => ?_⟩
  have hp := hh y hy
  rw [show 128*t = 2*(64*t) by ring,mul_assoc] at hp
  exact Nat.le_of_mul_le_mul_left hp (by decide)

def keep (E : Matrix X Y ℝ) (V : Finset Y) (x : X) :=
  V.filter fun y => E x y = 0

omit [Fintype Y] in
theorem half (h : Intact E t V) :
    ∃ A : Finset X, Fintype.card X ≤ 2*A.card ∧
      ∀ x ∈ A, (32*t-1)*V.card ≤ 32*t*(keep E V x).card := by
  let w := fun x => (V.filter fun y => E x y ≠ 0).card
  have hh : 64*t*∑ x, w x ≤ Fintype.card X*V.card := by
    have he : ∑ x, w x = ∑ y ∈ V, (Sparse.colSupport E y).card := by
      unfold w Sparse.colSupport
      simp only [card_filter]
      rw [sum_comm]
    rw [he,mul_sum,mul_comm (Fintype.card X)]
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := V) (fun y hy => h y hy)
  obtain ⟨A,ha,hw⟩ := Sparse.half w hh
  refine ⟨A,ha,fun x hx => ?_⟩
  have he : (keep E V x).card+w x = V.card := card_filter_add_card_filter_not _
  have hb := hw x hx
  rw [show 64*t=2*(32*t) by ring,mul_assoc] at hb
  have hl := Nat.le_of_mul_le_mul_left hb (by decide : 0 < 2)
  have hh' := Nat.mul_le_mul_left (32*t) he.ge
  rw [mul_add] at hh'
  rw [Nat.sub_mul,one_mul]
  omega

end LogRank.Abundant
