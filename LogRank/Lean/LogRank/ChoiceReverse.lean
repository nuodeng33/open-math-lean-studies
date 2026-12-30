module

public import LogRank.ChoiceReverseMax

/-! Quantitative reverse amplification. The selector is fixed before
choosing the leaf width or either of the two rectangle budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open LogRankConjecture JointAddress JointSelect
open scoped Classical
variable {X Y : Type} {s r b k j : ℕ}

variable {R : ℕ}

/-- The original fixed restriction also suffices without any change to
its price. The conclusion uses an explicit iterated selector. -/
theorem reverse [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} (hr : (commMatrix f).rank ≤ r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ r ∧ detCommComplexity g ≤ detCommComplexity f ∧
      ∀ b : ℕ, cost r b < detCommComplexity f → ∀ s : ℕ, 64 ≤ s →
        let F := tower g s (rounds b)
        2^(4*s-1) ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ 2^(4*s+overhead r b) ∧
        b ≤ detCommComplexity F ∧
        detCommComplexity F ≤ 4*s+4+3*rounds b*detCommComplexity f ∧
        ∀ k ≤ 2^(s-32), Resists F k b ∧ ¬ ProductRate.Patch F k b := by
  obtain ⟨I,J,_,_,_,_,l,e,h⟩ := JointAddress.fixed hr
  let g := fun i j => f (l i) (e j)
  have hg : (commMatrix g).rank ≤ r := (rank_pullInputs f l e).trans hr
  have hd : detCommComplexity g ≤ detCommComplexity f := ((computes_min f).pullInputs l e).cost_le
  refine ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,l,e,hg,hd,?_⟩
  intro b hb s hs F
  have hm : Mixed g (b+8) := smaller (h b hb) (by omega)
  have hu := tower_size (by omega : 1 ≤ s) g (rounds b)
  have ht : ∀ k ≤ 2^(s-32), Resists F k b := fun _ hk => tower_for_gain hs hk (fun _ => hm)
  exact ⟨tower_floor (by omega) g _, tower_rank (by omega) hg _,
    JointAddress.depth (ht 1 (Nat.one_le_pow _ _ (by decide))),
    hu.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _),
    fun k hk => ⟨ht k hk,(ht k hk).no_patch⟩⟩

/-- An unconditional comparison of three extremal functions of rank.
The two losses permit a fresh choice of rectangle and masks. -/
theorem reverse_tradeoff (hR : overhead r b+256 ≤ Nat.log 2 R)
    (hk : 1 ≤ k) (hb : 2^(overhead r b+132)*k^4 ≤ R) :
    min b (gain r (maxDepth r)) < maxOnset R k ∧
    maxOnset R k ≤ maxExact R k ∧ maxExact R k ≤ maxDepth R + 1 := by
  obtain ⟨t,ht⟩ := max_depth_mem r
  let q := min b (gain r (maxDepth r))
  have hq : q ≤ gain r (detCommComplexity t.f) := by rw [ht]; exact min_le_right _ _
  have he : overhead r q ≤ overhead r b := overhead_mono (min_le_left _ _)
  obtain ⟨A,B,_,_,_,_,F,hf,_,_,_,h⟩ := at_cap t.rank_le hq (by omega :
    overhead r q+256 ≤ Nat.log 2 R)
  have hv := h k ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right he 132))).trans hb)
  exact ⟨(onset_gt hk hv.1).trans_le ((max_bounds R hk).1 ⟨A,B,F,hf⟩),
    (max_bounds R hk).2⟩

theorem reverse_depth (hR : overhead r (gain r (maxDepth r))+256 ≤ Nat.log 2 R)
    (hk : 1 ≤ k) (hb : 2^(overhead r (gain r (maxDepth r))+132)*k^4 ≤ R) :
    maxDepth r ≤ (height r+1)*(maxOnset R k+12+height r)+3 := by
  have h := (reverse_tradeoff hR hk hb).1
  rw [min_self] at h
  exact (gain_price r (maxDepth r)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

/-- A parameter choice independent of the value of the original depth. -/
theorem reverse_all (hR : overhead r (r+1)+256 ≤ Nat.log 2 R)
    (hk : 1 ≤ k) (hb : 2^(overhead r (r+1)+132)*k^4 ≤ R) :
    maxDepth r ≤ (height r+1)*(maxOnset R k+12+height r)+3 := by
  have ht : gain r (maxDepth r) ≤ r+1 :=
    (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans
      ((Nat.sub_le _ _).trans (max_depth_le r)))
  have ho : overhead r (gain r (maxDepth r)) ≤ overhead r (r+1) := overhead_mono ht
  exact reverse_depth (by omega) hk ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right ho 132))).trans hb)

end LogRank.ChoiceTree
