module

public import LogRank.PrismStage

/-! An adaptive tree of linear restrictions. A bound along each branch counts parity information, including at unbalanced splits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset Real
open scoped Classical
open LogRank.Spread LogRank.Fork LogRankConjecture
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {n k r m t : ℕ} {a b : ℝ}

/-- A node retains the full input alphabet, possibly with repetitions. The shift
is chosen after the linear map. The same depth bound applies to all shifts. -/
inductive Tree (n k : ℕ) : (Cube n → Bool) → ℕ → Prop where
  | done {f : Cube n → Bool} {b : ℕ} (h : Expands (spec f) k) : Tree n k f b
  | split {f : Cube n → Bool} {b m : ℕ} (A : Cube n →ₗ[ZMod 2] Cube n)
      (ha : height (Fintype.card (LinearMap.ker A)) + m ≤ b)
      (branches : ∀ s, Tree n k (fun x => f (s + A x)) m) : Tree n k f b

def allowance (k r : ℕ) := (rate k * height r + 1) * height r

theorem tree_bound (k d : ℕ) (f : Cube n → Bool) (h : height (spec f).card ≤ d) :
    Tree n k f ((rate k * d + 1) * d) := by
  induction d generalizing f with
  | zero => exact ((height_pos _).not_ge h).elim
  | succ d ih =>
    rcases eq_empty_or_nonempty (spec f) with he|hf
    · exact Tree.done (by rw [he]; exact expands_empty)
    obtain ⟨A,hA,hs⟩ := stage f k hf
    refine Tree.split (m := (rate k * d + 1) * d) A ?_ ?_
    · rw [Nat.mul_succ (rate k * (d+1) + 1),add_comm _ (rate k * (d+1) + 1)]
      exact Nat.add_le_add
        (hA.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ d)) _))
    intro s
    rcases (hs s).2 with hd|hd
    · exact Tree.done hd
    rcases eq_empty_or_nonempty (spec (fun x => f (s + A x))) with he|hn
    · exact Tree.done (by rw [he]; exact expands_empty)
    exact ih _ (Nat.le_of_lt_succ ((drops hd (card_pos.mpr hn)).trans_le h))

theorem tree (f : Cube n → Bool) (k : ℕ) :
    Tree n k f (allowance k (commMatrix (table f)).rank) := by
  rw [← spec_rank]
  exact tree_bound k _ f le_rfl

theorem rank_restrict (f : Cube n → Bool) (s : Cube n) (A : Cube n →ₗ[ZMod 2] Cube n) :
    (commMatrix (table (fun x => f (s + A x)))).rank ≤ (commMatrix (table f)).rank := by
  have he : commMatrix (table (fun x => f (s + A x))) =
      (commMatrix (table f)).submatrix (fun x => s + A x) A := by
    ext x y
    simp only [commMatrix,table,Matrix.submatrix_apply,map_add,add_assoc]
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

end LogRank.Prism
