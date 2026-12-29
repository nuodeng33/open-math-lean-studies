module

public import LogRank.BoardExceptional
public import LogRank.PanelResistance

/-! If a column chooses the row map, a low-rank rectangle cover pulls back at the cost of the number of possible maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


theorem routed {f : X → Y → Bool} {g : A → B → Bool} [Fintype J]
    {v : Bool} (hp : Panels.Family g v d k)
    (p : J → X → A) (q : Y → B) (u : Y → J)
    (he : ∀ x y, f x y = g (p (u y) x) (q y)) :
    Panels.Family f v (Fintype.card J * d) k := by
  obtain ⟨U,V,hc,ht⟩ := hp
  let α := (Fintype.equivFinOfCardEq (show Fintype.card (J × Fin d) = Fintype.card J * d
    by rw [Fintype.card_prod,Fintype.card_fin])).symm
  refine ⟨fun i => (p (α i).1) ⁻¹' U (α i).2,
    fun i => {y | u y = (α i).1 ∧ q y ∈ V (α i).2},?_,?_⟩
  · intro x y h
    obtain ⟨j,hx,hy⟩ := hc _ _ ((he x y).symm.trans h)
    refine ⟨α.symm (u y,j),?_⟩
    simp [hx,hy]
  intro i R S _ _ l r hl hr
  have h (b : S) : u (r b) = (α i).1 := (hr b).1
  have hf : (fun a b => f (l a) (r b)) =
      fun a b => g (p (α i).1 (l a)) (q (r b)) := by
    funext a b
    rw [he,h]
  rw [hf]
  exact ht _ R S (p (α i).1 ∘ l) (q ∘ r) hl (fun b => (hr b).2)

theorem mask_price [Fintype J] [Fintype Y] (q : J → X → Bool) (u : Y → J) :
    (commMatrix fun x y => q (u y) x).rank ≤ Fintype.card J :=
  (rank_pullInputs (fun x j => q j x) id u).trans (Matrix.rank_le_card_width _)

end LogRank.Switchboard
