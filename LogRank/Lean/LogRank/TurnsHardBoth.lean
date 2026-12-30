module

public import LogRank.TurnsHardMirror

/-! The symmetric example has logarithmic unrestricted depth even as
the specified number of messages varies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open LogRankConjecture
variable {N k : ℕ}

theorem paired_depth (hn : 2 ≤ N) (k : ℕ) :
    k*height N+3 ≤ 2*height (2*N^k) := by
  have h₁ : 1 ≤ Nat.log 2 N := by
    exact (Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).mpr hn
  have h₂ : 2^(1+k*Nat.log 2 N) ≤ 2*N^k := by
    rw [pow_add,pow_one,Nat.mul_comm k,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega : N ≠ 0)) _)
  have h₃ := height_mono h₂
  rw [height,Nat.log_pow (by decide : 1 < 2)] at h₃
  have h₄ : k ≤ k * Nat.log 2 N := Nat.le_mul_of_pos_right _ h₁
  rw [height,Nat.mul_add,Nat.mul_one]
  omega

theorem hard_both (k : ℕ) (hn : 12 < N) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (f : X → X → Bool),
      Function.swap f = f ∧ (commMatrix f).rank = 2*N^k ∧
      PaddedIdentity f (2*N^k) ∧ Computes f (k*height N+3) ∧
      ∀ l : List ℕ, l.length ≤ k →
        Play l f ∨ Play l (Function.swap f) → ∃ w ∈ l, N ≤ 4*(w+2) ∧ w ≤ l.sum := by
  obtain ⟨X,Y,_,_,_,_,f,hr,hi,hc,_,hh⟩ := hard_family k (by omega : 0 < N)
  exact ⟨X ⊕ Y,inferInstance,inferInstance,pairedTable f,paired_symmetric f,
    paired_rank hi hr,hi.paired,paired_computes hi hc,fun _ hl hp => hh.cost hn hl (paired_pull hp)⟩

end LogRank.Turns
