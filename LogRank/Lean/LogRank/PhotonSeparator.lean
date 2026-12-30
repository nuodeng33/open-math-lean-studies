module

public import LogRank.PhotonBinary
public import LogRank.PhotonLedger

/-! A list of separating columns can be queried with its true conditional branch sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

variable [Fintype I]

def separates (f : X → Y → Bool) (T : Finset X) (U : Finset Y) :=
  ∀ x ∈ T, ∀ j ∈ T, (∀ y ∈ U, f x y = f j y) → x = j

def all_splits (f : X → Y → Bool) (z : Matrix X I ℝ) (q : ℝ) :=
  ∀ S T : Finset X, S ⊆ T → S.Nonempty → (T \ S).Nonempty →
    ∀ y c, (∀ i ∈ S, f i y = c) → (∀ i ∈ T \ S, f i y ≠ c) →
      SplitFee z S T (q * Share S T * (1-Share S T))

theorem val_nonpos (hz : ∀ x, z x ⬝ᵥ z x = 1) (hs : S.Nonempty) :
    0 ≤ -(view z S).val := neg_nonneg.mpr ((view z S).nonpos (trace_one hz hs).le)

theorem separate_bill (hz : ∀ x, z x ⬝ᵥ z x = 1) (hq : 0 ≤ q)
    (h : all_splits f z q) (U : Finset Y) (ht : T.Nonempty) (hi : separates f T U) :
    q * (log T.card)^2 ≤ 4*(U.card:ℝ)*(-(view z T).val) := by
  induction U using Finset.induction_on generalizing T with
  | empty =>
    have hone : T.card = 1 := le_antisymm
      (card_le_one.mpr (fun i h₁ j h₂ => hi _ h₁ _ h₂ (by simp))) ht.card_pos
    simp [hone]
  | @insert y U hy ih =>
    rw [card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one]
    obtain ⟨i,hi'⟩ := id ht
    have ht : T.Nonempty := ⟨i,hi'⟩
    let S := T.filter fun j => f j y = f i y
    have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi',rfl⟩⟩
    have hl : S ⊆ T := filter_subset _ _
    have lo : ∀ j ∈ S, f j y = f i y := fun _ hj => (mem_filter.mp hj).2
    have up : ∀ j ∈ T \ S, f j y ≠ f i y :=
      fun _ hj he => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,he⟩)
    have restrict {A : Finset X} (ha : A ⊆ T)
        (hc : ∀ j ∈ A, ∀ x ∈ A, f j y = f x y) : separates f A U := by
      intro j hj x hx he
      apply hi j (ha hj) x (ha hx)
      intro w hw
      rcases mem_insert.mp hw with e | hU
      · exact e.symm ▸ hc j hj x hx
      exact he w hU
    have hL := ih hs (restrict hl fun j hj x hx => (lo j hj).trans (lo x hx).symm)
    by_cases hu : (T \ S).Nonempty
    · have hR := ih hu (restrict sdiff_subset (by
        intro j hj x hx
        have h₁ := up j hj
        have h₂ := up x hx
        revert h₁ h₂
        cases f j y <;> cases f x y <;> cases f i y <;> decide))
      have hc : (S.card:ℝ) + (T \ S).card = T.card := by
        rw [add_comm]
        exact_mod_cast card_sdiff_add_card_eq_card hl
      have hfee := h _ _ hl hs hu y _ lo up
      have hp : Share S T = S.card / ((S.card:ℝ) + (T \ S).card) := by rw [hc];rfl
      have hh := binary_merge (card_pos hs) (card_pos hu) hp hq
        (val_nonpos hz hs) (val_nonpos hz hu) (val_nonpos hz ht) hL hR (by
          unfold SplitFee at hfee
          dsimp only at hfee
          unfold Share at hfee ⊢
          linarith only [hfee])
      rwa [hc] at hh
    have he : S = T := le_antisymm hl (sdiff_eq_empty_iff_subset.mp
      (not_nonempty_iff_eq_empty.mp hu))
    rw [he] at hL
    exact hL.trans (mul_le_mul_of_nonneg_right (by linarith) (val_nonpos hz ht))

theorem row_budget [Fintype Y] (hz : ∀ x, z x ⬝ᵥ z x = 1) (hq : 0 ≤ q)
    (h : all_splits f z q) (ht : T.Nonempty) (hi : Set.InjOn f T) :
    q * (log T.card)^2 ≤ 4*((commMatrix f).rank:ℝ)*log (Fintype.card I) := by
  obtain ⟨c,hc⟩ := row_separator f
  let U := univ.map c
  have hu : U.card = (commMatrix f).rank := by simp [U,matrix_eq]
  have he : separates f T U := by
    intro i hx j hy ha
    exact hi hx hy ((hc i j).mpr fun k => ha _ (mem_map_of_mem _ (mem_univ k)))
  have hb := separate_bill hz hq h U ht he
  rw [hu] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (entropy_cap _ (trace_one hz ht)) (by positivity))

end LogRank.Photon
