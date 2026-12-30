module

public import LogRank.LocalMaskCost

/-! Choose a common marked color, retaining half of the rows and at
least half of each selected mark list. Lift the resulting rectangle
from the restricted row type to the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Parcel

open Finset LogRankConjecture

private theorem larger {W : Type} (S : Finset W) (c : W → Bool) :
    ∃ w, S.card ≤ 2 * (S.filter fun i => c i = w).card := by
  have hh := card_filter_add_card_filter_not (s := S) (fun i => c i = true)
  simp only [Bool.not_eq_true] at hh
  by_cases h : S.card ≤ 2 * (S.filter fun i => c i = true).card
  · exact ⟨true,h⟩
  exact ⟨false,by omega⟩

theorem color {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] {f : X → Y → Bool} {P : X → Finset Y} {z : X → Z → ℝ}
    {u q r b b' : ℕ} (hf : (commMatrix f).rank ≤ r)
    (hp : ∀ x, Fintype.card Y ≤ 2^q * (P x).card)
    (hm : ∀ x y, y ∈ P x → Angle.Cheap u f z x y)
    (h : ∀ (T : Finset X) [Nonempty ↥T] (w : Bool) (P' : ↥T → Finset Y),
      (∀ x, Fintype.card Y ≤ 2^(q+1) * (P' x).card) →
      (∀ x y, y ∈ P' x → f x.val y = w) →
      (∀ x y, y ∈ P' x → Angle.Cheap u (fun i : ↥T => f i.val)
        (fun i => z i.val) x y) →
      (commMatrix (fun i : ↥T => f i.val)).rank ≤ r →
      ∃ (A : Finset ↥T) (B : Finset Y),
        Fintype.card ↥T ≤ 2^b * A.card ∧ Fintype.card Y ≤ 2^b' * B.card ∧
        ∀ x ∈ A, ∀ y ∈ B, f x.val y = w) :
    ∃ (A : Finset X) (B : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^(b+1) * A.card ∧ Fintype.card Y ≤ 2^b' * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, f x y = w := by
  classical
  choose c hc using fun x => larger (P x) (f x)
  obtain ⟨w,hw⟩ := larger univ c
  let T := univ.filter fun x => c x = w
  rw [card_univ] at hw
  change Fintype.card X ≤ 2 * T.card at hw
  have ht : 0 < T.card := by
    have hx := Fintype.card_pos (α := X)
    omega
  let _ : Nonempty ↥T := (card_pos.mp ht).to_subtype
  let P' (x : ↥T) := (P x.val).filter fun y => f x.val y = c x.val
  have h₁ (x : ↥T) : Fintype.card Y ≤ 2^(q+1) * (P' x).card := by
    rw [pow_succ,mul_assoc]
    exact (hp x.val).trans (Nat.mul_le_mul_left _ (hc x.val))
  have h₂ (x : ↥T) (y : Y) (hy : y ∈ P' x) : f x.val y = w :=
    (mem_filter.mp hy).2.trans (mem_filter.mp x.property).2
  have h₃ (x : ↥T) (y : Y) (hy : y ∈ P' x) :
      Angle.Cheap u (fun i : ↥T => f i.val) (fun i => z i.val) x y := by
    obtain ⟨d,v,hv,hx,h₀⟩ := hm x.val y (mem_filter.mp hy).1
    exact ⟨d,v,hv,hx,fun i hi => h₀ i.val hi⟩
  have h₄ : (commMatrix (fun i : ↥T => f i.val)).rank ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) (Subtype.val : ↥T → X) id).trans hf
  obtain ⟨A,B,hA,hB,hAB⟩ := h T w P' h₁ h₂ h₃ h₄
  let e : ↥T ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨A.map e,B,w,?_,hB,?_⟩
  · rw [card_map,pow_succ',mul_assoc]
    rw [Fintype.card_coe] at hA
    exact hw.trans (Nat.mul_le_mul_left 2 hA)
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact hAB i hi y hy

end LogRank.Parcel
