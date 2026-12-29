module

public import LogRank.MotionFibers

/-! Recover a uniform density threshold on many orbits and choose a common index. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × Y → Bool}
  {W U S : Finset (Q × Y)}

theorem pigeon {I : Type} {D : Finset I} {P : Q → I → Prop}
    (ht : T.Nonempty) (hc : D.card ≤ m) (h : ∀ a ∈ T, ∃ i ∈ D, P a i) :
    ∃ i ∈ D, ∃ T' ⊆ T, T.card ≤ m*T'.card ∧ ∀ a ∈ T', P a i := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨j,hj,_⟩ := h x hx
  let L (i : I) := T.filter fun a => P a i
  have hs : T ⊆ D.biUnion L := by
    intro a ha
    obtain ⟨i,hi,hh⟩ := h _ ha
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hh⟩⟩
  obtain ⟨i,hi,hm⟩ := D.exists_max_image (fun i => (L i).card) ⟨j,hj⟩
  exact ⟨i,hi,L i,filter_subset _ _,(card_le_card hs).trans
    ((card_biUnion_le_card_mul D L _ hm).trans (Nat.mul_le_mul_right _ hc)),
    fun _ ha => (mem_filter.mp ha).2⟩

variable [Fintype Y] [Nonempty Y]

theorem keep (hs : supported S T) (hh : T.card * Fintype.card Y ≤ 2^k * S.card) :
    ∃ T' ⊆ T, T.card ≤ 2^(k+1)*T'.card ∧ Bundle (Motion.part S T') T' (k+1) := by
  let N := Fintype.card Y
  let R := fun a => N ≤ 2^(k+1) * (over S a).card
  let T' := T.filter R
  refine ⟨T',filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2,?_⟩
  · have h (a : Q) : 2^(k+1) * (over S a).card ≤
        N + (if R a then 2^(k+1)*N else 0) := by
      split
      · exact le_trans (Nat.mul_le_mul_left _ (card_le_univ _)) (Nat.le_add_left _ _)
      next he => exact (lt_of_not_ge he).le.trans (Nat.le_add_right _ _)
    have hu := sum_le_sum (s := T) (fun a _ => h a)
    rw [← Finset.mul_sum,← split_orbits hs,sum_add_distrib,← sum_filter,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_left_comm (T.filter R).card] at hu
    have h₂ := Nat.mul_le_mul_left 2 hh
    rw [← mul_assoc 2 (2^k),← pow_succ'] at h₂
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Y))
    rw [mul_assoc]
    change T.card * N ≤ 2^(k+1)*(T'.card*N)
    change 2*(T.card * N) ≤ _ at h₂
    unfold T'
    omega
  · intro a ha
    rw [part_over _ ha]
    exact (mem_filter.mp ha).2

theorem Bundle.keep_part (h : Bundle W T b) (hs : S ⊆ W) (hm : W.card ≤ 2^d*S.card) :
    ∃ T' ⊆ T, T.card ≤ 2^(b+d+1)*T'.card ∧ Bundle (Motion.part S T') T' (b+d+1) :=
  keep (fun u hu => h.support u (hs hu)) (combine h.total hm)

end LogRank.Motion
