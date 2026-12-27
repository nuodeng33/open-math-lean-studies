module

public import LogRank.ProductRankBound

/-!
A large restriction works for the whole ambient space. The
measure of rows discarded can be made much smaller than any
prescribed reciprocal of a finite dimension.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open ProductGrowth Matrix Finset

variable {X : Type} [Fintype X] {D K : ℕ}

def Almost (A : Finset X) (K : ℕ) := K*(Fintype.card X-A.card) ≤ Fintype.card X

theorem large_thick [Nonempty X] (E : Space X) (hd : 2 ≤ K)
    (he : K*dim E ≤ D) (hp : 0 < D) :
    ∃ A : Finset X, A.Nonempty ∧ Almost (X := X) A K ∧ Thick E A D := by
  classical
  let d (A : Finset X) := dim (pull (Subtype.val : ↥A → X) E)
  let t (A : Finset X) := D * (Fintype.card X - A.card) + Fintype.card X*d A
  obtain ⟨A,_,ha⟩ := (univ : Finset (Finset X)).exists_min_image t univ_nonempty
  have hm : D * (Fintype.card X - A.card) ≤ Fintype.card X * dim E := by
    have h := ha univ (mem_univ _)
    simp only [t,card_univ,tsub_self,mul_zero,zero_add] at h
    exact (Nat.le_add_right _ _).trans (h.trans (Nat.mul_le_mul_left _ (dim_pull _ _)))
  have hA : Almost A K := by
    unfold Almost
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm]
    apply (Nat.mul_le_mul_left _ hm).trans
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left _ he).trans_eq (Nat.mul_comm _ _)
  have hu : Fintype.card X ≤ A.card * D := by
    by_cases hz : dim E = 0
    · rw [hz,mul_zero] at hm
      have : Fintype.card X - A.card ≤ 0 :=
        Nat.le_of_mul_le_mul_left (hm.trans_eq (Nat.mul_zero D).symm) hp
      exact (show Fintype.card X ≤ A.card by omega).trans (Nat.le_mul_of_pos_right _ hp)
    have hh := Nat.mul_le_mul_right (Fintype.card X-A.card) hd
    have ht : 2 ≤ D := hd.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < dim E)).trans he)
    have hl := Nat.mul_le_mul_left A.card ht
    unfold Almost at hA
    omega
  refine ⟨A,card_pos.mp (Nat.pos_of_mul_pos_right
    (Fintype.card_pos.trans_le hu)),hA,hu,?_⟩
  intro w hw hn
  let B := A \ ambient (supp w)
  have hb : B.card = A.card - (supp w).card := by
    unfold B
    rw [card_sdiff_of_subset (Sparse.ambient_subset _),stable_ambient_card]
  have hc : (supp w).card ≤ A.card := by
    rw [← stable_ambient_card]
    exact card_le_card (Sparse.ambient_subset _)
  have hs : Fintype.card X-B.card = Fintype.card X-A.card+(supp w).card := by
    have := card_le_univ A
    omega
  have hl : d B < d A := exposed_pull E hw hn
  have ht := ha B (mem_univ _)
  have h' := Nat.mul_le_mul_left (Fintype.card X) hl
  rw [Nat.mul_succ] at h'
  unfold t at ht
  rw [hs,Nat.mul_add,Nat.mul_comm D (supp w).card] at ht
  omega

end LogRank.Masking
