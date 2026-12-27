module

public import NonrationalStatementCore
public import Fourteen.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

/-! Both configurations use the same projective calculation. Slots are
ordered X Y Z A B C D E F z d U V W. The auxiliary slot d is allowed
to equal V. The five required forms need only the following entries. -/

def needed (f : Fin 20) (i : Fin 14) : Bool :=
  (f == 17 && i != 10) || f == 15 || f == 12 || f == 16 ||
    (f == 10 && (i == 11 || i == 12))

def Anchors {V : Type} [AddCommGroup V] [Module ℝ V]
    (p : Fin 14 → V) (L : Fin 20 → (V →ₗ[ℝ] ℝ)) : Prop :=
  ∀ f i, needed f i = true →
    if onFace f i then L f (p i) = 0 else 0 < L f (p i)

theorem Pattern.anchors {p L} (h : Pattern p L) : Anchors p L := fun f i _ ↦ h f i

variable {p : Fin 14 → Vec} {L : Fin 20 → Form}

theorem Anchors.zero (h : Anchors p L) (f : Fin 20) (i : Fin 14)
    (hn : needed f i = true) (hz : onFace f i = true) : L f (p i) = 0 := by
  simpa only [hz, ite_true] using h f i hn

theorem Anchors.pos (h : Anchors p L) (f : Fin 20) (i : Fin 14)
    (hn : needed f i = true) (hz : onFace f i = false) : 0 < L f (p i) := by
  simpa [hz] using h f i hn



end Fourteen
