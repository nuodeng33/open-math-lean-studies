module

public import LogRank.EvenPanel
public import LogRank.GraphExponent

/-! The true Boolean rank is controlled even though each row stores a separate word per leaf. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


theorem address_rank (n : ℕ) (hq : 0 < q) :
    (bitMatrix (address n q)).rank ≤ (7*q)^(2^n) := by
  let Z := Word n q × Label n q
  let e : Z ≃ Fin (Fintype.card Z) := Fintype.equivFin Z
  let x₀ : Word n q := fun _ _ => true
  let y₀ : Label n q := fun _ => ⟨0,hq⟩
  let a (i : Fin (Fintype.card Z)) := (e.symm i).1
  let b (i : Fin (Fintype.card Z)) := (e.symm i).2
  let g (w : Leaf n) (i : Fin (Fintype.card Z)) (v : Fin q) := a i w v
  let h (w : Leaf n) (i j : Fin (Fintype.card Z)) := g w i (b j w)
  have hl (w : Leaf n) : (bitMatrix (h w)).rank ≤ q :=
    (rank_pullInputs (g w) id (fun j => b j w)).trans
      ((Matrix.rank_le_card_width _).trans (Fintype.card_fin _).le)
  have hr := network_rank hq h hl
  have he : address n q = fun x y => network h (e (x,y₀)) (e (x₀,y)) := by
    funext x y
    simp only [network,h,g,a,b,Equiv.symm_apply_apply,address]
  rw [he]
  exact (rank_pullInputs (network h) (fun x => e (x,y₀)) (fun y => e (x₀,y))).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans hr)

end LogRank.ParityGrid
