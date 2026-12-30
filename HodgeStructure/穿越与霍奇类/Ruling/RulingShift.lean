import RulingSigns
import RulingPair

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} {G : Type*} [AddCommGroup G] (c : DoubleCover G)

abbrev Blocks (I : Type*) (c : DoubleCover G) := I × EvenSide c
abbrev Positions (I : Type*) (c : DoubleCover G) := Blocks I c × Bool
abbrev Wds (I : Type*) (c : DoubleCover G) := Positions I c → I × G

def origin (I : Type*) (c : DoubleCover G) : Positions I c ≃ I × G :=
  (Equiv.prodAssoc I (EvenSide c) Bool).trans
    (Equiv.prodCongr (Equiv.refl I) (label c))

def signedShift (b : Bool) (a : G) := if b then -a else a

def translate (d : Blocks I c → G) (w : Wds I c) : Wds I c :=
  fun p => ((w p).1,(w p).2 + signedShift p.2 (d p.1))

theorem shift_add (a b : Blocks I c → G) (w : Wds I c) :
    translate c a (translate c b w) = translate c (a+b) w := by
  funext p
  rcases p with ⟨i,_|_⟩ <;> simp [translate,signedShift,add_assoc,add_comm]

theorem shift_zero (w : Wds I c) : translate c 0 w = w := by
  funext p
  simp [translate,signedShift]

def action (d : Blocks I c → G) : Equiv.Perm (Wds I c) where
  toFun := translate c d
  invFun := translate c (-d)
  left_inv w := by rw [shift_add,neg_add_cancel,shift_zero]
  right_inv w := by rw [shift_add,add_neg_cancel,shift_zero]

def marker (I : Type*) (c : DoubleCover G) : Wds I c :=
  fun p => (p.1.1,if p.2 then c.t else 0)

def order (d : Blocks I c → G) (i : Blocks I c) : Blocks I c :=
  (i.1,((label c).symm (d i)).1)

def turns (x : G) : Equiv.Perm Bool :=
  if ((label c).symm x).2 then Equiv.swap false true else 1

theorem turn_label (a : EvenSide c) (b b' : Bool) :
    label c (a,turns c (label c (a,b)) b') =
      (if b' then c.t else 0) + signedShift b' (label c (a,b)) := by
  cases b'
  · cases b <;> simp [turns,signedShift]
  · have h := label_flip c a b
    rw [sub_eq_add_neg] at h
    cases b <;> simpa [turns,signedShift] using h

theorem turn_sign (x : G) : Equiv.Perm.sign (turns c x) = c.eval x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (label c).surjective x
  rw [label_phase]
  cases b <;> simp [turns]

theorem marker_image (d : Blocks I c → G) :
    action c d (marker I c) = pairWord (origin I c) (order c d) (fun i => turns c (d i)) := by
  funext p
  change (p.1.1, (if p.2 then c.t else 0) + signedShift p.2 (d p.1)) =
    (p.1.1, label c (((label c).symm (d p.1)).1,turns c (d p.1) p.2))
  obtain ⟨⟨a,b⟩,he⟩ := (label c).surjective (d p.1)
  rw [← he,Equiv.symm_apply_apply,turn_label]

end
end RulingTrace
