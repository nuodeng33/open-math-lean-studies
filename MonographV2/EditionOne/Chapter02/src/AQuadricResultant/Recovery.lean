module

public import AQuadricResultant.Pencil

/-! Abstract, explicitly guarded system-to-chart recovery. Concrete instantiation in System. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricResultant
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

/-- Every condition used to recover the omitted coordinates is explicit.
A concrete recovery is obtained from the exact original high-row equivalence. -/
structure Recovery (K : Type*) [Field K] where
  pencil : AResultant.Pencil K
  system : AQuadric.Point K → Prop
  openAt : K → Prop
  wChart : K → K → K
  multiplier : K → K → K
  k_ne_zero : pencil.κ ≠ 0
  open_iff : ∀ l, openAt l ↔ pencil.c.eval l ≠ 0
  force_u : ∀ x, system x → openAt x.l → x.u ≠ 0
  recover : ∀ u w l g, u ≠ 0 → (system ⟨u,w,l,g⟩ ↔
    w = wChart u l ∧ g = multiplier u l ∧ pencil.common l u)

namespace Recovery

variable (r : Recovery K)

def openSolutions := {x : AQuadric.Point K // r.system x ∧ r.openAt x.l}

def encodeOpen (x : r.openSolutions) : r.pencil.chartSolutions := by
  have hu := r.force_u x.val x.property.1 x.property.2
  have h := (r.recover x.val.u x.val.w x.val.l x.val.g hu).1 x.property.1
  exact ⟨(x.val.l,x.val.u), (r.open_iff x.val.l).1 x.property.2, h.2.2⟩

def decodeOpen (z : r.pencil.chartSolutions) : r.openSolutions := by
  let l := z.val.1
  let u := z.val.2
  have hu : u ≠ 0 := r.pencil.common_ne_zero z.property.1 r.k_ne_zero z.property.2
  exact ⟨⟨u,r.wChart u l,l,r.multiplier u l⟩,
    (r.recover u (r.wChart u l) l (r.multiplier u l) hu).2 ⟨rfl,rfl,z.property.2⟩,
    (r.open_iff l).2 z.property.1⟩

def openEquiv : r.openSolutions ≃ r.pencil.chartSolutions where
  toFun := r.encodeOpen
  invFun := r.decodeOpen
  left_inv x := by
    have hu := r.force_u x.val x.property.1 x.property.2
    have h := (r.recover x.val.u x.val.w x.val.l x.val.g hu).1 x.property.1
    apply Subtype.ext
    change AQuadric.Point.mk x.val.u (r.wChart x.val.u x.val.l) x.val.l
      (r.multiplier x.val.u x.val.l) = x.val
    calc
      _ = AQuadric.Point.mk x.val.u x.val.w x.val.l x.val.g := by rw [h.1,h.2.1]
      _ = _ := rfl
  right_inv z := by
    apply Subtype.ext
    rfl

theorem card_openSolutions [IsAlgClosed K] (h : r.pencil.Bounds)
    (hc : IsCoprime r.pencil.c r.pencil.c.derivative) (ha : r.pencil.axis ≠ 0)
    (hQc : IsCoprime r.pencil.Q r.pencil.c) (hsep : r.pencil.Q.Separable)
    (hdeg : r.pencil.Q.natDegree = 22) :
    Nat.card r.openSolutions = 22 := by
  calc
    Nat.card r.openSolutions = Nat.card r.pencil.chartSolutions :=
      Nat.card_congr r.openEquiv
    _ = 22 := r.pencil.card_chartSolutions h hc ha hQc hsep hdeg

end Recovery
end
end MultiplicationBudget.AQuadricResultant
