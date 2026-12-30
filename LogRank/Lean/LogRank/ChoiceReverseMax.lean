module

public import LogRank.ChoiceReverseCap

/-! The worst communication and rectangle losses at a rank cap are
attained. The domains in these extrema range over all finite nonempty types. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open LogRankConjecture JointAddress JointSelect
open scoped Classical
variable {X Y : Type} {s r b k j : ℕ}

/-- A finite nonempty Boolean table with its ordinary real rank bound. -/
structure TableAt (r : ℕ) where
  X : Type
  Y : Type
  [rows : Fintype X]
  [cols : Fintype Y]
  [row : Nonempty X]
  [col : Nonempty Y]
  f : X → Y → Bool
  rank_le : (commMatrix f).rank ≤ r

attribute [instance] TableAt.rows TableAt.cols TableAt.row TableAt.col

theorem tableAt_nonempty (r : ℕ) : Nonempty (TableAt r) := by
  refine ⟨⟨Unit,Unit,fun _ _ => false,?_⟩⟩
  rw [show commMatrix (fun _ _ : Unit => false) = 0 by ext; simp [commMatrix],
    Matrix.rank_zero]
  exact Nat.zero_le _

def maxDepth (r : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ t : TableAt r, detCommComplexity t.f ≤ d}

def maxOnset (r k : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ t : TableAt r, onset t.f k ≤ d}

def maxExact (r k : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ t : TableAt r, exactLoss t.f k ≤ d}

theorem depth_le_max (t : TableAt r) : detCommComplexity t.f ≤ maxDepth r := by
  have h : ∀ a : TableAt r, detCommComplexity a.f ≤ r+1 :=
    fun a => (computes_rank_succ a.f).cost_le.trans (Nat.succ_le_succ a.rank_le)
  exact Nat.sInf_mem (s := {d : ℕ | ∀ a : TableAt r, detCommComplexity a.f ≤ d}) ⟨_,h⟩ t

private theorem attained (v : TableAt r → ℕ)
    (hv : ∀ t, v t ≤ sInf {d : ℕ | ∀ a, v a ≤ d}) :
    ∃ t, v t = sInf {d : ℕ | ∀ a, v a ≤ d} := by
  let m := sInf {d : ℕ | ∀ a, v a ≤ d}
  by_cases h : m = 0
  · obtain ⟨t⟩ := tableAt_nonempty r
    exact ⟨t,le_antisymm (hv t) (h.trans_le (Nat.zero_le _))⟩
  have he : ¬ ∀ t, v t ≤ m-1 := by
    intro hn
    have hi : m ≤ m-1 := Nat.sInf_le (s := {d : ℕ | ∀ a, v a ≤ d}) hn
    omega
  push Not at he
  obtain ⟨t,ht⟩ := he
  exact ⟨t,le_antisymm (hv t) (by change m ≤ v t; omega)⟩

theorem max_depth_mem (r : ℕ) : ∃ t : TableAt r, detCommComplexity t.f = maxDepth r :=
  attained (fun t : TableAt r => detCommComplexity t.f) depth_le_max

theorem max_depth_le (r : ℕ) : maxDepth r ≤ r+1 := by
  obtain ⟨t,ht⟩ := max_depth_mem r
  rw [← ht]
  exact (computes_rank_succ t.f).cost_le.trans (Nat.succ_le_succ t.rank_le)

theorem max_bounds (r : ℕ) (hk : 1 ≤ k) :
    (∀ t : TableAt r, onset t.f k ≤ maxOnset r k) ∧
    maxOnset r k ≤ maxExact r k ∧ maxExact r k ≤ maxDepth r + 1 := by
  have hu : ∀ t : TableAt r, exactLoss t.f k ≤ maxDepth r+1 := by
    intro t
    obtain ⟨_,_,_,hm,hd⟩ := onset_bounds t.f hk
    exact (hm.trans hd).trans (Nat.succ_le_succ (depth_le_max t))
  have he : ∀ t : TableAt r, exactLoss t.f k ≤ maxExact r k :=
    Nat.sInf_mem (s := {d : ℕ | ∀ t : TableAt r, exactLoss t.f k ≤ d}) ⟨_,hu⟩
  have hv : ∀ t : TableAt r, onset t.f k ≤ maxExact r k :=
    fun t => (onset_bounds t.f hk).2.2.1.trans (he t)
  exact ⟨Nat.sInf_mem (s := {d : ℕ | ∀ t : TableAt r, onset t.f k ≤ d}) ⟨_,hv⟩,
    Nat.sInf_le (s := {d : ℕ | ∀ t : TableAt r, onset t.f k ≤ d}) hv,
    Nat.sInf_le (s := {d : ℕ | ∀ t : TableAt r, exactLoss t.f k ≤ d}) hu⟩

theorem max_losses_mem (r : ℕ) (hk : 1 ≤ k) :
    (∃ t : TableAt r, onset t.f k = maxOnset r k) ∧
    (∃ t : TableAt r, exactLoss t.f k = maxExact r k) := by
  have hu : ∀ t : TableAt r, exactLoss t.f k ≤ maxDepth r+1 := by
    intro t
    obtain ⟨_,_,_,hm,hd⟩ := onset_bounds t.f hk
    exact (hm.trans hd).trans (Nat.succ_le_succ (depth_le_max t))
  exact ⟨attained (fun t : TableAt r => onset t.f k) (max_bounds r hk).1,
    attained (fun t : TableAt r => exactLoss t.f k)
      (Nat.sInf_mem (s := {d : ℕ | ∀ t : TableAt r, exactLoss t.f k ≤ d}) ⟨_,hu⟩)⟩

end LogRank.ChoiceTree
