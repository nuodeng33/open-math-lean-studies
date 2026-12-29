module

public import LogRank.CascadeInteractive

/-! Choose the dyadic scale from the error count. If the error is large, the minority bound alone suffices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

theorem fallback (hr : (commMatrix f).rank ≤ r) (hj : r ≤ 4^j+1) (p : ℕ) :
    detCommComplexity f ≤ price r p j := by
  by_contra! hd
  obtain ⟨I,J,_,_,l,e,s,m,S,T,_,hs,hc⟩ :=
    witness hr (a := 1) (j := j) (by simpa using hj) hd
  let g := fun i j => f (l i) (e j)
  have he := hc.high
  cases m with
  | zero =>
    unfold spend at he
    simp only [pow_zero,mul_one] at hs
    omega
  | succ m =>
    obtain ⟨w,hw⟩ := SparsePhase.minority (block g S T)
    unfold SparsePhase.SparseAt at hw
    rw [SparsePhase.count_inside,Fintype.card_coe,Fintype.card_coe] at hw
    have : 0 < 4^(m+1) := by positivity
    have hm : s+1 ≤ 1*4^(m+2) := by rw [pow_succ 4 (m+1)];omega
    exact (amplify (w := w) hc Subset.rfl Subset.rfl (q := 0) (by simp) (by simp)
      (by decide) hm (by rw [spend,extra];omega)).not_ge hw

theorem round (b : ℕ) : ∃ j : ℕ, 8*b ≤ 4^j ∧ 2^j-1 ≤ Nat.sqrt (32*b) := by
  have hex : ∃ j : ℕ, 8*b ≤ 4^j := ⟨8*b, (show 8*b < 2^(8*b) from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (by decide) _)⟩
  let j := Nat.find hex
  refine ⟨j,Nat.find_spec hex,?_⟩
  by_cases h : j = 0
  · simp [h]
  have hp : 4^(j-1) < 8*b := lt_of_not_ge (Nat.find_min hex (by change j-1 < j;omega))
  apply le_trans (Nat.sub_le (2^j) 1)
  rw [Nat.le_sqrt,← sq,← pow_mul,Nat.mul_comm j 2,pow_mul]
  change 4^j ≤ _
  rw [show j = j-1+1 by omega,pow_succ]
  omega

end LogRank.Cascade
