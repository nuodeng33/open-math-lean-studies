module

public import LogRank.DyadEntropy

/-! Condition on a sum. The two posterior copies in the existing
Balog–Szemerédi–Gowers inequality control the posterior self-distance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup G]

theorem self_conditional (ht : Binary G) (p : Law A) (X Y : A → G) :
    E (law p (fun a => X a+Y a)) (fun t =>
      let q := post p (fun a => X a+Y a) X t
      R q q) ≤
      2*(4*(info p X + info p Y + info p (fun a => X a+Y a)) - 6*joint p X Y) := by
  let S := fun a => X a+Y a
  let Z := diagSum (fun _ => ()) X Y
  have hb := bsg ht p (fun _ => ()) X Y
  simp only [given_const] at hb
  have hf (a : A) : fiber p Z (Z a) = fiber p S (S a) := by
    simp only [fiber,law,Z,S,diagSum,Prod.mk.injEq,true_and]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
  change E (law p S) (fun t => R (post p S X t) (post p S X t)) ≤
    2*E (law p Z) (fun t => R (post p Z X t) (post p Z Y t))
  rw [E_law,E_law,← E_mul]
  apply E_le
  intro a _
  simp only [post,hf]
  exact self_le ht _ _

theorem shifted_bound (ht : Binary G) (p : Law A) (X Y : A → G) :
    E (law p Y) (fun y =>
      let q := post p Y X y
      R q q) ≤
      8*(info p X + info p (fun a => X a+Y a)) - 4*info p Y - 12*given p X Y := by
  have h := self_conditional ht p X (fun a => X a+Y a)
  simp only [cancel2 ht] at h
  have he : joint p X (fun a => X a+Y a) = joint p Y X := by
    apply info_same
    intro a b
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hs⟩
      rw [hx] at hs
      exact ⟨add_left_cancel hs,hx⟩
    rintro ⟨hy,hx⟩
    simp only [hx,hy,and_self]
  rw [given]
  apply h.trans
  linarith only [he]

end LogRank.Dyad
