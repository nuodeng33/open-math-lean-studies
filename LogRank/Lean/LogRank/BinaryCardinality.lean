module

public import LogRank.WeightedGrowth

/-! An upper bound on the number of points separated by
binary functions, from all degrees through the chosen cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open ProductGrowth
variable {X : Type} [Fintype X] {V : Space X}

theorem start [Nonempty X] (V : Space X) (k : ℕ) : 2^k ≤ weight (series V) k := by
  induction k with
  | zero =>
    simp only [pow_zero,weight,series]
    exact dim_pos le_rfl
  | succ k ih =>
    rw [pow_succ',weight]
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.le_add_right _ _)

theorem singleton (V : Space X) (h : Fintype.card X ≤ 1) (k : ℕ) :
    4^k*Fintype.card X ≤ weight (series V) k ^ 2 := by
  cases isEmpty_or_nonempty X with
  | inl => simp
  | inr =>
    have he : Fintype.card X = 1 := Nat.le_antisymm h Fintype.card_pos
    rw [he,mul_one,show 4 = (2:ℕ)^2 by decide,← pow_mul,mul_comm 2 k,pow_mul]
    exact Nat.pow_le_pow_left (start V k) _

theorem lower (k : ℕ) (h : Binary V) (h₁ : 1 ≤ V) (hn : Fintype.card X ≤ k+1) :
    4^k * Fintype.card X ≤ weight (series V) k ^ 2 := by
  classical
  induction k generalizing X with
  | zero => exact singleton V hn 0
  | succ k ih =>
    by_cases ht : Fintype.card X ≤ 1
    · exact singleton V ht _
    obtain ⟨x,x',he⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    obtain ⟨v,hv,hx,hx',hu⟩ := h x x' he
    let p (i : X) := v i = 0
    let l := (Subtype.val : {i // p i} → X)
    let r := (Subtype.val : {i // ¬ p i} → X)
    have hA : Fintype.card {i // p i} < Fintype.card X :=
      Fintype.card_subtype_lt (x := x') (by unfold p; simp [hx'])
    have hB : Fintype.card {i // ¬ p i} < Fintype.card X :=
      Fintype.card_subtype_lt (x := x) (not_not.mpr hx)
    have hc := Fintype.card_subtype_compl p
    have hs : Fintype.card X =
        Fintype.card {i // p i} + Fintype.card {i // ¬ p i} := by omega
    have hl : ∀ i, v (l i) = 0 := fun i => i.property
    have hr : ∀ i, v (r i) = 1 := fun i => (hu i.val).resolve_left i.property
    have h₀ := ih (h.restrict (l := l) Subtype.val_injective)
      ((pull_one l).ge.trans (pull_le h₁)) (by omega)
    have h₂ := ih (h.restrict (l := r) Subtype.val_injective)
      ((pull_one r).ge.trans (pull_le h₁)) (by omega)
    rw [hs]
    rcases le_total (Fintype.card {i // ¬ p i}) (Fintype.card {i // p i}) with hlo|hlo
    · exact two_sons h₀ h₂ hlo (branch l r hv hl hr k)
    rw [Nat.add_comm (Fintype.card {i // p i})]
    exact two_sons h₂ h₀ hlo (branch r l
      (V.sub_mem (Submodule.one_le.mp h₁) hv)
      (fun i => by simp [hr]) (fun i => by simp [hl]) k)

end LogRank.BinaryGrowth
