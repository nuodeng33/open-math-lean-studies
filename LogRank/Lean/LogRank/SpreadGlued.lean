module

public import LogRank.SpreadCoupled

/-! Transferring the entropy bound along the two conditional copies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

def coupled (p : Law A) (F : A → I) (u v : A → G) :=
  copyLaw p (diagSum F u v) u v

theorem base_info (p : Law A) (F : A → I) (u v : A → G) :
    info (coupled p F u v) (fun z => z.1.1) = info p F := by
  exact congrArg H (copy_left p (diagSum F u v) u v (fun i _ => i.1))

theorem glued (ht : Binary G) (p : Law A) (F : A → I) (u v : A → G) :
    joint (coupled p F u v) (fun z => z.1.1) (fun z => z.2.1+z.2.2)
      + H (coupled p F u v) + 2 * info p F ≤ 2 * (joint p F u + joint p F v) := by
  let m := coupled p F u v
  let Z (z : Trip I G) := z.1.1
  have h₁ : joint m Z (fun z => z.2.1) = joint p F u :=
    congrArg H (copy_left p (diagSum F u v) u v (fun i x => (i.1,x)))
  have h₂ : joint m Z (fun z => z.2.2) = joint p F v :=
    congrArg H (copy_right p (diagSum F u v) u v (fun i x => (i.1,x)))
  have h₃ : joint m Z (fun z => z.1.2+z.2.1) = joint p F v := by
    have h := copy_left p (diagSum F u v) u v (fun i x => (i.1,i.2+x))
    have hh (a : A) : (u a+v a)+u a = v a := by rw [add_comm,cancel2 ht]
    simp only [diagSum,hh] at h
    exact congrArg H h
  have h₄ : joint m Z (fun z => z.1.2+z.2.2) = joint p F u := by
    have h := copy_right p (diagSum F u v) u v (fun i x => (i.1,i.2+x))
    have hh (a : A) : (u a+v a)+v a = u a := by rw [add_assoc,ht,add_zero]
    simp only [diagSum,hh] at h
    exact congrArg H h
  have hs := trip_bound ht m
  have he : info m Z = info p F := base_info _ _ _ _
  change joint m Z _ + H m + 2 * info p F ≤ _
  change joint m Z _ + H m + 2 * info m Z ≤ joint m Z _ + joint m Z _ +
    (joint m Z _ + joint m Z _) at hs
  rw [h₁,h₂,h₃,h₄,he] at hs
  linarith only [hs]

end LogRank.Spread
