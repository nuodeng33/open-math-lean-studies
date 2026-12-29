module

public import LogRank.TallyIncidence
public import LogRank.TallyExactRank

/-! Every rank above an explicit exponential-in-square-root threshold supports a square of maximum depth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


def blockSize (n : ℕ) := max 16 (2*Nat.sqrt n+3)

def ceiling (n : ℕ) := 131328*blockSize n

theorem blockSize_large (n : ℕ) : 4*n+6 < blockSize n * blockSize n := by
  have h := Nat.lt_succ_sqrt' n
  have hl : 2*Nat.sqrt n + 3 ≤ blockSize n := le_max_right _ _
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul hl hl)
  nlinarith only [h]

/-- All prescribed ranks in an interval occur. The square comes from
distinct cliques and stable sets of one graph, with all singletons retained. -/
theorem spectrum (hn : 0 < n) (hr : 2^ceiling n ≤ r) (hm : r ≤ 2^n) :
    ∃ (G : Graph r) (l : Fin (2^n) ↪ G.Clique) (e : Fin (2^n) ↪ G.Stable),
      (∀ i, G.left i ∈ Set.range l) ∧ (∀ i, G.right i ∈ Set.range e) ∧
      Exhibit (fun i j => G.meet (l i) (e j)) r := by
  obtain ⟨G,hG⟩ := hard_graph (m := blockSize n) (le_max_left _ _) hr
  exact ⟨G,G.select hn hm (fun h => (Nat.pow_lt_pow_right
    (by decide : 1 < 2) (blockSize_large n)).not_ge (hG _ h))⟩

theorem exact_rank (hn : 0 < n) (hr : 2^ceiling n ≤ r) (hm : r ≤ 2^n) :
    ∃ F : Fin (2^n) → Fin (2^n) → Bool, Exhibit F r := by
  obtain ⟨_,_,_,_,_,he⟩ := spectrum hn hr hm
  exact ⟨_,he⟩

theorem necessary (hn : 0 < n) (hm : r ≤ 2^n) (hs : Evasive.Saves r n) :
    r < 2^ceiling n := by
  by_contra! hr
  obtain ⟨F,hF⟩ := exact_rank hn hr hm
  exact Nat.not_succ_le_self _ (hF.depth.symm.trans_le (hs F hF.rank))


theorem within (hn : 0 < n) :
    ∃ F : Fin (2^n) → Fin (2^n) → Bool, Exhibit F (min (2^ceiling n) (2^n)) := by
  by_cases h : 2^ceiling n ≤ 2^n
  · rw [min_eq_left h]
    exact exact_rank hn le_rfl h
  rw [min_eq_right (lt_of_not_ge h).le]
  let F := fun i j : Fin (2^n) => decide (i=j)
  have hd : ∀ i j, F (id i) (id j) = decide (i=j) := fun _ _ => rfl
  have he := diag_rank hd
  have hp : Unique F (fun i => {i}) (fun j => {j}) := by
    refine ⟨fun i j => by simp [F],?_⟩
    simp
  have hj : detCommComplexity F = n+1 := by
    apply le_antisymm (Evasive.upper F)
    by_contra! hx
    have hc := Evasive.total ((computes_iff F).mpr (show detCommComplexity F ≤ n by omega))
    have hl := Evasive.rank_twice F
    have hh : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
    omega
  exact ⟨F,exhibit hp (fun _ _ h => Set.singleton_eq_singleton_iff.mp h)
    (fun _ _ h => Set.singleton_eq_singleton_iff.mp h)
    (fun i => ⟨i,rfl⟩) (fun i => ⟨i,rfl⟩) hj⟩

theorem nonvacuous (hn : 2^38 ≤ n) : ceiling n ≤ n := by
  have hs : 2^19 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hb : ceiling n ≤ 2^19*n.sqrt := by unfold ceiling blockSize; omega
  exact hb.trans ((Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le n))

end LogRank.Tally
