module

public import TensorFrontiers.TR19.Borsuk.Subdivision

/-! Nested hemispheres in arbitrary dimension, with refinements preserving their boundaries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

variable {X : Type} [InvolutiveNeg X] (p : ℕ → X)

def hemi : ℕ → Cochain X → Bit
  | 0, f => f [p 0]
  | q+1, f => hemi q (push (p (q+1)) f + antipode (push (p (q+1)) f))

theorem hemi_succ (i : ℕ) (g : Cochain X) :
    hemi p (i+1) g = hemi p i (push (p (i+1)) g + antipode (push (p (i+1)) g)) := rfl

theorem anti_twice (f : Cochain X) : antipode (antipode f) = f := by
  funext l
  simp [antipode,List.map_map]

theorem hemi_add (i : ℕ) (f g : Cochain X) :
    hemi p i (f+g) = hemi p i f + hemi p i g := by
  induction i generalizing f g with
  | zero => rfl
  | succ i ih =>
    rw [hemi_succ,hemi_succ,hemi_succ,push_add,antipode_add,← ih]
    apply congrArg (hemi p i)
    ac_rfl

theorem hemi_boundary (i : ℕ) (f : Cochain X) :
    hemi p (i+1) (cob f) = hemi p i (f + antipode f) := by
  induction i generalizing f with
  | zero =>
    rw [hemi_succ,push_cob,antipode_add]
    simp [hemi,antipode,cob_cons,push]
    grind
  | succ i ih =>
    have h (g : Cochain X) : hemi p (i+1) (cob g) =
        hemi p (i+1) (antipode (cob g)) := by
      rw [antipode_cob,ih,ih,anti_twice,add_comm]
    rw [hemi_succ,push_cob,antipode_add]
    simp only [hemi_add]
    rw [h]
    grind

def refined (c : List X → X) (r i : ℕ) : Cochain X →+ Bit :=
  AddMonoidHom.mk' (fun f => hemi p i (refineN c (i+1) r f)) (by
    intro f g
    rw [refineN_add,hemi_add])

theorem refined_step (c : List X → X) (ha : ∀ l, c (l.map Neg.neg) = -c l)
    (r i : ℕ) (f : Cochain X) :
    refined p c r (i+1) (cob f) = refined p c r i (f+antipode f) := by
  change hemi p (i+1) (refineN c (i+1+1) r (cob f)) =
    hemi p i (refineN c (i+1) r (f+antipode f))
  rw [refineN_cob,hemi_boundary,refineN_add,refineN_antipode c ha]

end TensorFrontiers.TR19.Hopf
