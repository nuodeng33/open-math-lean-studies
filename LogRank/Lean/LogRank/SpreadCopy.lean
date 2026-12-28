module

public import LogRank.SpreadConditional

/-! Two conditionally independent samples on the same fiber. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


def copyLaw (p : Law A) (F : A → I) (u : A → B) (v : A → C) :=
  draw (law p F) fun i => pair (post p F u i) (post p F v i)

theorem copy_left (p : Law A) (F : A → I) (u : A → B) (v : A → C)
    (g : I → B → D) :
    law (copyLaw p F u v) (fun z => g z.1 z.2.1) = law p (fun x => g (F x) (u x)) := by
  apply law_ext
  intro f
  simp only [copyLaw,E_law,E_draw,E_pair,post,E_const]
  simpa only [E_law] using E_fiber p F (fun i x => f (g i (u x)))

theorem copy_right (p : Law A) (F : A → I) (u : A → B) (v : A → C)
    (g : I → C → D) :
    law (copyLaw p F u v) (fun z => g z.1 z.2.2) = law p (fun x => g (F x) (v x)) := by
  apply law_ext
  intro f
  simp only [copyLaw,E_law,E_draw,E_pair,post,E_const]
  simpa only [E_law] using E_fiber p F (fun i x => f (g i (v x)))

theorem copy_entropy (p : Law A) (F : A → I) (u : A → B) (v : A → C) :
    H (copyLaw p F u v) = info p F + (given p u F + given p v F) := by
  simp only [copyLaw,H_draw,H_pair,E_add,post_entropy,info]

variable [AddCommGroup G]

theorem copy_plus (p : Law A) (F : A → I) (u v : A → G) :
    E (law p F) (fun i => H (plus (post p F u i) (post p F v i))) =
      given (copyLaw p F u v) (fun z => z.2.1+z.2.2) Prod.fst := by
  have he : law (copyLaw p F u v) (fun z => (z.1,z.2.1+z.2.2)) =
      draw (law p F) (fun i => plus (post p F u i) (post p F v i)) := by
    apply law_ext
    intro f
    simp only [copyLaw,E_law,E_draw,E_pair,E_plus]
  rw [given,joint,info,he,H_draw,info,copyLaw,law_fst,add_sub_cancel_left]

end LogRank.Spread
