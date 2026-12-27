module

public import LogRank.VariableSplit

/-! A lower estimate for every admissible real weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

open BinaryGrowth ProductGrowth
variable {X : Type} [Fintype X] {V : Space X} {z : ℝ} {d : ℕ}

theorem step {A B : Type} [Fintype A] [Fintype B]
    (l : A → X) (r : B → X) {v : X → ℝ} (hv : v ∈ V)
    (hl : ∀ x, v (l x) = 0) (hr : ∀ y, v (r y) = 1) (k : ℕ)
    (hz : 0 ≤ z) (he : 2 ≤ (1+z)^d)
    (ha : (Fintype.card A:ℝ) ≤ value z (series (pull l V)) k ^ d)
    (hb : (Fintype.card B:ℝ) ≤ value z (series (pull r V)) k ^ d)
    (hn : Fintype.card B ≤ Fintype.card A) :
    (Fintype.card A:ℝ)+Fintype.card B ≤ value z (series V) (k+1) ^ d := by
  have hh : series (pull l V) 0 ≤ series V 0 := by
    unfold series
    rw [← pull_pow]
    exact dim_pull _ _
  have ht := le_split (b := series (pull r V)) hz hh (cost_cut l r hv hl hr) k
  have hp := nonneg hz (series (pull l V)) k
  have hq := nonneg hz (series (pull r V)) k
  exact (combine hz he hp hq ha hb hn).trans
    (pow_le_pow_left₀ (add_nonneg hp (mul_nonneg hz hq))
      ((add_le_add (inc hz _ _) le_rfl).trans ht) _)

theorem lower (hz : 0 ≤ z) (hd : 2 ≤ (1+z)^d)
    (k : ℕ) (h : Binary V) (h₁ : 1 ≤ V) (hn : Fintype.card X ≤ k+1) :
    (Fintype.card X:ℝ) ≤ value z (series V) k ^ d := by
  classical
  induction k generalizing X with
  | zero => exact scalar hz d 0 V hn
  | succ k ih =>
    by_cases ht : Fintype.card X ≤ 1
    · exact scalar hz d _ V ht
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
    rw [hs,Nat.cast_add]
    rcases le_total (Fintype.card {i // ¬ p i}) (Fintype.card {i // p i}) with hlo|hlo
    · exact step l r hv hl hr k hz hd h₀ h₂ hlo
    rw [add_comm]
    exact step r l (V.sub_mem (Submodule.one_le.mp h₁) hv)
      (fun i => by simp [hr]) (fun i => by simp [hl]) k hz hd h₂ h₀ hlo

end LogRank.Weighted
