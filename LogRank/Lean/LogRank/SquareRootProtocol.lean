module

public import LogRank.SparseHalving

/-!
An unconditional square-root bound using the original bit
protocol. The order is known from Sudakov and Tomon. The proof
here uses only finite sign sums in the rectangle step.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open LogRankConjecture

def work (j : ℕ) := 200032*2^j

theorem levels (j : ℕ) : AllBelow (4^j+1) (work j) := by
  induction j with
  | zero =>
    intro X Y _ _ f hf
    apply (computes_rank_succ _).weaken
    unfold work
    omega
  | succ j ih =>
    by_cases hz : j=0
    · subst j
      intro X Y _ _ f hf
      apply (computes_rank_succ _).weaken
      unfold work
      norm_num at hf ⊢
      omega
    let R := 4^(j+1)+1
    let q := (R+1)/2
    have hp : 4 ≤ 4^j := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ j)
    have hR : R = 4^j*4+1 := by rw [← pow_succ]
    have hq : 4 ≤ q := by unfold q; omega
    have he : (q+1)/2=4^j+1 := by unfold q; omega
    have hl : AllBelow ((q+1)/2) (work j) := he.symm ▸ ih
    have h₂ := half (j := j+1) hq (show q ≤ R by unfold q; omega) hl
    have h₁ := half (R := R) (j := j+1) (by omega) le_rfl h₂
    intro X Y _ _ f hf
    apply (h₁ X Y f hf).weaken
    unfold work bitCost
    rw [pow_succ]
    omega

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem protocol (f : X → Y → Bool) :
    Computes f (work (OrthogonalBound.level (bitMatrix f).rank)) :=
  levels _ X Y f (OrthogonalBound.scale _).1

theorem root (f : X → Y → Bool) :
    detCommComplexity f ≤ 400064*(Nat.sqrt (commMatrix f).rank+1) := by
  apply (protocol f).cost_le.trans
  have h := (OrthogonalBound.scale (bitMatrix f).rank).2.2
  exact (Nat.mul_le_mul_left 200032 h).trans_eq (by rw [← Nat.mul_assoc]; rfl)

end LogRank.SparsePhase
