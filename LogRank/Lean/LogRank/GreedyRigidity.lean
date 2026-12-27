module

public import LogRank.GreedyDirection
public import LogRank.RealMenuCriterion
public import LogRank.SparseCriterion

/-! Exact menus and rank rigidity from independent row selection. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {r g b a d n u q : ℕ}

theorem Sparse.Edits.greedy_menu (h : Sparse.Edits f r a b g) (hg : 2 ≤ g) (hb : 8*b ≤ r)
    (hf : (bitMatrix f).rank ≤ r) :
    realMenuMin f (Sparse.retain (2*g) r)
      (2^(a+(8*b+1))*((bitMatrix f).rank+1)) = 0 :=
  (realMenuMin_zero_iff f _ (by positivity)).mpr (h.greedy_library hg hb hf)

theorem Stable.strip_barrier (hs : Stable f d n) (hq : 0 < q) (hg : 0 < g)
    (hr : g*q+(bitMatrix f).rank ≤ g*(bitMatrix f).rank)
    (hn : g*(a+1) ≤ n) (A : Finset X) (ha : Fintype.card X ≤ 2^a*A.card) :
    ¬ Thin f q A := by
  intro h
  have hm : Fintype.card X * Fintype.card Y ≤ 2^a * (A.card*(Finset.univ : Finset Y).card) := by
    rw [Finset.card_univ,← mul_assoc]
    exact Nat.mul_le_mul_right _ ha
  have hlt := Sparse.stable_rank_barrier hs A Finset.univ hq hg hr hn hm
  exact hlt.not_ge ((rank_pullInputs (strip f A) id
    (Subtype.val : ↥(Finset.univ : Finset Y) → Y)).trans h)

/-- On every pair of large subsets the ambient power inequality
forces more than a b/r fraction of arbitrary real edits to achieve
a rank drop of 1/g. The required exponent is linear in g. -/
theorem Stable.greedy_rigidity (hs : Stable f d n) (hg : 0 < g)
    (hr : 2 ≤ (bitMatrix f).rank) (hb : 4*b ≤ (bitMatrix f).rank)
    (hn : 2*g*(a+4*b+2) ≤ n)
    (S : Finset X) (T : Finset Y) (hx : Fintype.card X ≤ 2^a*S.card)
    (hy : Fintype.card Y ≤ 2^a*T.card)
    (L : Matrix ↥S ↥T ℝ)
    (hl : g*L.rank+(bitMatrix f).rank ≤ g*(bitMatrix f).rank) :
    b*(S.card*T.card) < (bitMatrix f).rank * nnz (bitMatrix (block f S T) - L) := by
  by_contra! he
  let r := (bitMatrix f).rank
  let q := (r+L.rank)/2
  have hp : 0 < q := by unfold q r; omega
  have hg' : 0 < 2*g := by omega
  have hd : 2*g*q+r ≤ 2*g*r := (Sparse.le_retain hg').mp
    (Sparse.greedy_retain hg (le_refl r) hl)
  rcases Greedy.strip_of_edits S T L (by omega) le_rfl hb he with h|h
  · obtain ⟨U,_,hc,hu⟩ := h
    apply hs.strip_barrier hp hg' hd (a := a+1) ((Nat.mul_le_mul_left _ (by omega)).trans hn) U
    · rw [pow_succ,mul_assoc]
      exact hx.trans (Nat.mul_le_mul_left _ hc)
    exact hu
  obtain ⟨V,_,hc,hv⟩ := h
  apply hs.swap.strip_barrier hp hg' (by rw [swap_rank f]; exact hd) (a := a+4*b)
    ((Nat.mul_le_mul_left _ (by omega)).trans hn) V
  · rw [pow_add,mul_assoc]
    exact hy.trans (Nat.mul_le_mul_left _ hc)
  exact hv

/-- With the same parameters as Rule.stable, one can charge a smaller
exponent. This estimate also handles the small-rank boundary. -/
theorem Sparse.Rule.greedy_stable (h : Sparse.Rule r a b g) (hg : 0 < g)
    (hn : 2*g*(a+4*b+2) ≤ n) : StableRule r 0 n := by
  intro X Y _ _ F hf hs
  by_contra! hhigh
  by_cases hb : 4*b ≤ (bitMatrix F).rank
  · obtain ⟨S,T,hx,hy,L,hL,he⟩ := h _ _ F hhigh hf
    exact he.not_gt (hs.greedy_rigidity hg hhigh hb hn S T hx hy L hL)
  have := Nat.le_mul_of_pos_left (a+4*b+2) (Nat.mul_pos (by decide : 0 < 2) hg)
  exact hhigh.not_ge (Sparse.low_rank hs (by omega))

end LogRank
