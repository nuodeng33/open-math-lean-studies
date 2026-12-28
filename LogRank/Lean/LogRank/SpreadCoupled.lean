module

public import LogRank.SpreadCopy

/-! A Shannon estimate for two descriptions of the same difference. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


theorem shared_upper (p : Law A) (z : A → I) (d : A → B) (f : A → C) (g : A → D)
    (h : ∀ a b, f a = f b → g a = g b → d a = d b) :
    joint p (fun a => (z a,d a)) f + info p z ≤ joint p z f + joint p z g := by
  apply le_trans _ (submodular p z f g)
  rw [add_comm]
  apply add_le_add_right
  apply info_mono
  intro a b e
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨⟨e.1,h a b e.2.1 e.2.2⟩,e.2.1⟩

variable [AddCommGroup G]

theorem two_descriptions (p : Law A) (z : A → I) (a b c d : A → G)
    (he : ∀ x, a x + b x = c x + d x)
    (hi : Function.Injective (fun x => ((z x,a x+b x),a x,c x))) :
    joint p z (fun x => a x + b x) + H p + 2 * info p z ≤
      joint p z a + joint p z b + (joint p z c + joint p z d) := by
  have hs := submodular p (fun x => (z x,a x+b x)) a c
  have ht : joint p (fun x => (z x,a x+b x)) (fun x => (a x,c x)) = H p := H_inj p hi
  rw [ht] at hs
  have h₁ := shared_upper p z (fun x => a x+b x) a b (fun _ _ h k => congrArg₂ (·+·) h k)
  have h₂ := shared_upper p z (fun x => a x+b x) c d
    (fun x y h k => by rw [he,he,h,k])
  unfold joint at h₁ h₂ ⊢
  unfold joint at hs
  linarith only [h₁,h₂,hs]

abbrev Trip (I G : Type) := (I × G) × (G × G)

def diagSum (F : A → I) (u v : A → G) (a : A) := (F a, u a+v a)

theorem trip_bound (ht : Binary G) (p : Law (Trip I G)) :
    joint p (fun z => z.1.1) (fun z => z.2.1+z.2.2) + H p +
      2 * info p (fun z => z.1.1) ≤
      joint p (fun z => z.1.1) (fun z => z.2.1) + joint p (fun z => z.1.1) (fun z => z.2.2)
      + (joint p (fun z => z.1.1) (fun z => z.1.2+z.2.1)
       + joint p (fun z => z.1.1) (fun z => z.1.2+z.2.2)) := by
  apply two_descriptions
  · intro z; exact (cancel_cross ht _ _ _).symm
  rintro ⟨⟨x,y⟩,a,b⟩ ⟨⟨x',y'⟩,a',b'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨rfl,hs⟩,rfl,hk⟩ := h
  rw [add_left_cancel hs,add_right_cancel hk]

end LogRank.Spread
