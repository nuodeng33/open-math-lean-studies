module

public import LogRank.ChoiceTreeBuild

/-! Repeat one arbitrary Boolean selector at every node above a Walsh leaf.
The same selector is used at each depth, on independent inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open LogRankConjecture JointAddress JointSelect
open scoped Classical
variable {X Y : Type} {s r b k j : ℕ}

def Canopy (X : Type) (s : ℕ) : ℕ → Type
  | 0 => Leaf s
  | j+1 => Input X (Canopy X s j)

instance canopyFinite (X : Type) [Fintype X] (s : ℕ) : (j : ℕ) → Fintype (Canopy X s j)
  | 0 => inferInstanceAs (Fintype (Leaf s))
  | j+1 =>
    let _ := canopyFinite X s j
    inferInstanceAs (Fintype (Input X (Canopy X s j)))

instance canopyNonempty (X : Type) [Nonempty X] (s : ℕ) : (j : ℕ) → Nonempty (Canopy X s j)
  | 0 => inferInstanceAs (Nonempty (Leaf s))
  | j+1 =>
    let _ := canopyNonempty X s j
    inferInstanceAs (Nonempty (Input X (Canopy X s j)))

def tower (f : X → Y → Bool) (s : ℕ) :
    (j : ℕ) → Canopy X s j → Canopy Y s j → Bool
  | 0 => leaf s
  | j+1 => gate f (tower f s j)

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

theorem tower_size (hs : 1 ≤ s) (f : X → Y → Bool) (j : ℕ) :
    2^s ≤ (commMatrix (tower f s j)).rank ∧
    (commMatrix (tower f s j)).rank ≤
      (2*(commMatrix f).rank+1)^(3*j) * 2^(4*s) ∧
    detCommComplexity (tower f s j) ≤ 4*s+4+3*j*detCommComplexity f := by
  induction j with
  | zero =>
    rw [Nat.mul_zero, pow_zero, one_mul, Nat.zero_mul, Nat.add_zero]
    exact ⟨leaf_floor hs, leaf_rank s, leaf_cost s⟩
  | succ j ih =>
    refine ⟨ih.1.trans (rank_lower f (tower f s j)), ?_, ?_⟩
    · rw [show 3*(j+1) = 3+3*j by omega, pow_add, mul_assoc]
      exact (rank_upper_sharp f (tower f s j)).trans (Nat.mul_le_mul_left _ ih.2.1)
    apply (communication f (tower f s j)).trans
    rw [show 3*(j+1) = 3+3*j by omega, add_mul]
    have := ih.2.2
    omega

theorem tower_rank (hs : 1 ≤ s) (hr : (commMatrix f).rank ≤ r) (j : ℕ) :
    (commMatrix (tower f s j)).rank ≤ 2^(4*s+3*j*(height r+1)) := by
  have ht : 2*(commMatrix f).rank+1 ≤ 2^(height r+1) := by
    rw [pow_succ]
    have := lt_two_height r
    omega
  rw [Nat.add_comm (4*s), pow_add, Nat.mul_comm (3*j), pow_mul]
  exact (tower_size hs f j).2.1.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _))

end LogRank.ChoiceTree
