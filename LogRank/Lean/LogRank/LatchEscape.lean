module

public import LogRank.LatchConflict

/-! A fixed pair of large strips excludes only a very small fraction
of the possible next rows. The witnesses and their errors need not be fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

variable [Fintype X] [Fintype Y]

theorem scarce (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (hr' : (bitMatrix f).rank < 2^h) (hk : 0 < k) (ha : 8*(h*k) ≤ a)
    (hu : 8*finrank ℝ U ≤ 7*(bitMatrix f).rank) :
    (bitMatrix f).rank^k*(univ.filter fun x => (bitMatrix f).row x ∈ U).card <
      Fintype.card X := by
  by_contra! he
  let S := univ.filter fun x => (bitMatrix f).row x ∈ U
  have hb := retains hc hr hr' hk ha (S:=S) (T:=univ)
    (by rw [card_univ,← mul_assoc];exact Nat.mul_le_mul_right _ he)
  have ht : (bitMatrix (block f S univ)).rank ≤ finrank ℝ U := by
    let N := (bitMatrix f).submatrix (Subtype.val : ↥S → X) id
    apply (N.rank_submatrix_le id (Subtype.val : ↥(univ : Finset Y) → Y)).trans
    rw [← finrank_span_range_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (mem_filter.mp x.property).2
  omega

theorem escape (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (hr' : (bitMatrix f).rank < 2^h) (hk : m+1 ≤ k) (ha : 8*(h*k) ≤ a)
    (hA : Fintype.card Y ≤ (bitMatrix f).rank^m*A.card)
    (hB : Fintype.card Y ≤ (bitMatrix f).rank^m*B.card) :
    (bitMatrix f).rank^k*(univ.filter fun x => (bitMatrix f).row x ∈
      conflict f A B ((bitMatrix f).rank^(m+3))).card < Fintype.card X := by
  have he : 8*(h*(m+1)) ≤ a :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)).trans ha
  have hl := tiny hc hr hr' he hA
  have hl' := tiny hc hr hr' he hB
  apply scarce hc hr hr' (by omega) ha
  let n := (bitMatrix f).rank^(m+3)
  let L := Submodule.span ℝ ({1} : Set (Y → ℝ))
  have hm : finrank ℝ L ≤ 1 :=
    (finrank_span_le_card (R:=ℝ) ({1} : Set (Y → ℝ))).trans (by simp)
  have h₀ := Submodule.finrank_sup_add_finrank_inf_eq (loss f A n) (loss f B n)
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (loss f A n ⊔ loss f B n) L
  unfold conflict
  unfold n L at *
  omega

end LogRank.Latch
