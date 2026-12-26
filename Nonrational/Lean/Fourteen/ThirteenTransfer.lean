module

public import Fourteen.ThirteenBasic
public import Fourteen.TransferShared

/-!
# Transferring the thirteen-point incidence certificate

The five columns D, E, Z, U and V and the rows α, β, γ, 18 and 3 give the
triangular subpattern. The other finite checks certify separation and incidence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NonrationalFourPolytopes

namespace Thirteen.Transfer

open Fourteen

def table : Fourteen.Transfer.Certificate 13 (Fin 21) where
  incident := Thirteen.onFace
  separates := by decide
  touches := by decide
  corners := ![6, 7, 2, 10, 11]
  walls := ![0, 1, 2, 18, 3]
  triangular := by decide

abbrev vertices (p : Fin 13 → Point) : Finset Point := Fourteen.Transfer.vertices p

lemma coe_vertices (p : Fin 13 → Point) : (vertices p : Set Point) = Set.range p :=
  Fourteen.Transfer.coe_vertices p

variable {p : Fin 13 → Point} {L : Fin 21 → Form}

theorem vertex_set (h : Thirteen.Pattern (hom ∘ p) L) :
    IsVertexSet (vertices p) ∧ (vertices p).card = 13 :=
  table.vertex_set h

theorem pattern_transfer (h : Thirteen.Pattern (hom ∘ p) L) {W : Finset Point}
    (e : Faces (vertices p) ≃o Faces W) :
    ∃ (w : Fin 13 → Point) (M : Fin 21 → Form), (∀ i, w i ∈ W) ∧
      Thirteen.Pattern (hom ∘ w) M :=
  table.pattern_transfer h e

end Thirteen.Transfer
