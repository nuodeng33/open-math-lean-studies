module

public import LogRank.TurnsCore

/-! Read out the final answer and charge the final bit in the ordinary binary tree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture
variable {l : List ℕ}

theorem Play.computes (h : Play l f) : Computes f (l.sum + 1) := by
  induction h with
  | done out he =>
    refine ⟨Protocol.sendLeft out Protocol.leaf, ?_,le_rfl⟩
    exact funext fun x => funext fun y => he x y
  | @send X Y f a l first g _ he ih =>
    choose P hP hc using fun i => (ih i).swap
    obtain ⟨t,hd,h⟩ := sendLeft (h := a) (Fintype.card_fin (2^a)).le first P hc
    refine ⟨t,funext fun x => funext fun y => ?_,hd.trans (by simp [add_assoc])⟩
    rw [h,hP]
    exact he x y

theorem of_reply (h : Mail.Reply f a b) : Play [a,b] f := by
  obtain ⟨p,q,u,hu⟩ := h
  refine Play.send p (fun i y x => u x (q i y)) ?_ hu
  intro i
  exact Play.send (q i) (fun j x _ => u x j)
    (fun j => Play.done (fun x => u x j) (fun _ _ => rfl)) (fun _ _ => rfl)

theorem Play.widen (h : Play (a::l) f) (hw : a ≤ b) : Play (b::l) f := by
  cases h with
  | send p g hg he =>
    let e := Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
    let u := Function.invFun e
    exact Play.send (e ∘ p) (fun i => g (u i)) (fun i => hg _)
      (fun x y => by
        rw [Function.comp_apply, show u (e (p x)) = p x from
          Function.leftInverse_invFun e.injective (p x)]
        apply he)

end LogRank.Turns
