module

public import LogRank.SpreadSums

/-! Entropy identities for independent pairs and their sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


theorem law_left (p : Law A) (q : Law B) (f : A → C) :
    law (pair p q) (fun z => f z.1) = law p f := by
  apply law_ext
  intro w
  simp only [E_law,E_pair,E_const]

theorem law_right (p : Law A) (q : Law B) (f : B → C) :
    law (pair p q) (fun z => f z.2) = law q f := by
  apply law_ext
  intro w
  simp only [E_law,E_pair,E_const]

theorem info_pair (p : Law A) (q : Law B) (f : A → C) (g : B → D) :
    joint (pair p q) (fun z => f z.1) (fun z => g z.2) = info p f + info q g := by
  rw [joint,info,law_pair,H_pair]
  rfl

variable [AddCommGroup G]

theorem plus_laws (p : Law A) (q : Law B) (f : A → G) (g : B → G) :
    law (pair p q) (fun z => f z.1 + g z.2) = plus (law p f) (law q g) := by
  apply law_ext
  intro w
  simp only [E_law,E_pair,E_plus]

theorem add_info (p q : Law G) :
    info (pair p q) (fun z => z.1+z.2) = H (plus p q) := rfl

theorem joint_sum (p q : Law G) :
    joint (pair p q) (fun z => z.1+z.2) Prod.fst = H p + H q := by
  rw [joint,info,← H_pair]
  apply H_inj
  rintro ⟨x,y⟩ ⟨z,t⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hs,rfl⟩ := h
  rw [add_left_cancel hs]

theorem given_pad (p : Law A) (q : Law B) (f : A → G) (g : B → G) :
    given (pair p q) (fun z => f z.1 + g z.2) Prod.fst = info q g := by
  have he := given_recover (pair p q) Prod.fst (fun z => f z.1 + g z.2)
    (fun z => g z.2) (fun _ _ eq => by rw [eq];simp)
  rw [he,given]
  have hh := info_pair p q (fun a => a) g
  rw [info_id] at hh
  have hl : info (pair p q) Prod.fst = H p := by rw [info,pair,law_fst]
  rw [hl,hh,add_sub_cancel_left]

end LogRank.Spread
