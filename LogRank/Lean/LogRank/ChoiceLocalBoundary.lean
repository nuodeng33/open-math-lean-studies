module

public import LogRank.ChoiceLocalSharp

/-! At budget r to the one fourth power the forbidden rectangle loss still grows as a positive power of log log r. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

open JointAddress (Resists)
open ChoiceTree (low high)

theorem logs (hr : 1024 ≤ Nat.log 2 (height r)) :
    2*Nat.log 2 (height r) ≤ Nat.log 2 r := by
  let n := Nat.log 2 (height r)
  have he : 2*n+1 ≤ 2^n := by
    have h₀ : 3 ≤ n := by unfold n; omega
    generalize n = i at h₀ ⊢
    induction i,h₀ using Nat.le_induction with
    | base => decide
    | succ n hh ih =>
      rw [pow_succ]
      omega
  have ht := he.trans (Nat.pow_log_le_self _ (height_pos r).ne')
  exact Nat.le_of_succ_le_succ ht

theorem boundary (hr : 1024 ≤ Nat.log 2 (height r)) :
    let ℓ := 2*Nat.log 2 (height r)
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ r ∧ height r ≤ 16*height (commMatrix f).rank ∧
      (detCommComplexity f:ℝ) ≤ 6*height r + high ℓ ∧
      ∀ k : ℕ, k^4 ≤ r → ∀ b : ℕ, (b:ℝ) ≤ low ℓ →
        Resists f k b ∧ ¬ ProductRate.Patch f k b := by
  intro ℓ
  obtain ⟨X,Y,_,_,_,_,f,h₁,h₂,_,hd,_,hh⟩ := (sharp (by omega) (logs hr)).2
  refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,h₁,h₂,hd,?_⟩
  intro k hk
  apply hh
  rw [mul_comm 2 (Nat.log 2 (height r)),pow_mul,mul_comm]
  exact Nat.mul_le_mul (hk.trans (Nat.le_succ r))
    (Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 (height_pos r).ne').trans
      (height_mono (Nat.le_succ r))) _)

end LogRank.ChoiceLocal
