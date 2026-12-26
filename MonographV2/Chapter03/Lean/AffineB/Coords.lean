module

public import AffineB.Change

/-! The thirteen, eight, eight and two source slots are stored in the reflection order. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

abbrev Labels (K : Type) := Fin 31 → K

variable {K : Type} [CommRing K]

def decode (x : Labels K) : Flags K :=
  let u : OctHead K := ⟨x 21,x 13,x 29⟩
  let r : Residue K := ⟨x 4,x 24,x 16,x 30⟩
  let p : Prefix K := ⟨u,x 23-x 21,x 15-x 13,r,((x 14,x 22),x 1),((x 17,x 25),x 3),x 0,x 2⟩
  let t : TailOut K := ⟨x 5,((x 18,x 26),x 7),x 6,((x 19,x 27),x 9),x 8,x 10,
    ((x 20,x 28),x 12),x 11⟩
  (p,t)

def encode (y : Flags K) : Labels K :=
  let p := y.1
  let t := y.2
  ![p.c₀,p.c.2,p.d₀,p.d.2,p.v.d₈,t.α,t.u₀,t.u.2,t.v₀,t.v.2,t.β,t.r₀,t.r.2,
    p.u.B,p.c.1.1,p.u.B+p.l,p.v.d₅,p.d.1.1,t.u.1.1,t.v.1.1,t.r.1.1,
    p.u.A,p.c.1.2,p.u.A+p.k,p.v.d₆,p.d.1.2,t.u.1.2,t.v.1.2,t.r.1.2,p.u.G,p.v.d₃]

lemma encode_decode (x : Labels K) : encode (decode x) = x := by
  funext i
  fin_cases i <;> first | rfl | simp [encode,decode]

lemma decode_encode (y : Flags K) : decode (encode y) = y := by
  simp [decode,encode]

def flat : Flags K ≃ Labels K where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

end
end MultiplicationBudget.AffineB
