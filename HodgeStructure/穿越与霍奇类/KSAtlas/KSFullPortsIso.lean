import KSFullRecodeExit

namespace KSPorts
open KSLane KSRecode
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (move)
open KSBlock (oneD defaultD)
open KSArrow (slotAt)
variable {A B M N : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [AddCommGroup N]

def chain (D : A →+ A) (E : B →+ B) (F : A →+ B) :=
  ∀ x, E (F x)=F (D x)

structure Admissible (D : A →+ A) (E : B →+ B) (F : A →+ B) (R : B →+ A) : Prop where
  law : chain D E F
  left : ∀ x, R (F x)=x
  right : ∀ y, F (R y)=y

variable {D : A →+ A} {E : B →+ B} {F : A →+ B} {R : B →+ A}

theorem Admissible.reverse (p : Admissible D E F R) : Admissible E D R F := by
  refine ⟨?_,p.right,p.left⟩
  intro x
  have h := congrArg R (p.law (R x))
  rw [p.left,p.right] at h
  exact h.symm

theorem same (d : A →+ A) :
    Admissible d d (AddMonoidHom.id _) (AddMonoidHom.id _) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

variable {L : M →+ M} {G : B →+ M}

theorem before (h : chain D E F) (u : signed E L G) : signed D L (G.comp F) := by
  intro x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,←h _]
  exact u (F x)

theorem after (h : signed D E F) (u : chain E L G) : signed D L (G.comp F) := by
  intro x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,u _,←map_add,h x,map_zero]

def across (f : A →+ B) (g : M →+ N) (H : B →+ M) : A →+ N :=
  g.comp (H.comp f)

end
end KSPorts