module

public import Fourteen.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Thirteen
open Fourteen

/-- Point labels in order X, Y, Z, A, B, C, D, E, F, z, U, V, W. -/
def masks : Fin 21 → ℕ :=
  ![7812, 3668, 3266, 5396, 344, 5536, 4768, 281, 2633, 1457, 1179, 2123, 163, 2595, 781, 4389, 4645, 1114, 2722, 844, 340]

def onFace (f : Fin 21) (i : Fin 13) : Bool := (masks f).testBit i.val

def Pattern (p : Fin 13 → Vec) (L : Fin 21 → Form) : Prop :=
  ∀ f i, if onFace f i then L f (p i) = 0 else 0 < L f (p i)

end Thirteen
