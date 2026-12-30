import KSFullOctetPoint

namespace KSOctet
open Filter Topology KSPatch KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical
variable {Ω Ψ : Opened}

theorem regularConstant (c : ℂ) : regular (Ω:=Ω) (fun _ => c) := by
  intro x e
  apply replace (f:=fun _ => c) ⟨contDiffAt_const,differentiableAt_const _⟩
  filter_upwards [near e] with y t
  rw [atPoint _ t]

def functions (Ω : Opened) : Subring (Ω → ℂ) where
  carrier := {f | regular f}
  zero_mem' := regularConstant _
  one_mem' := regularConstant _
  neg_mem' := by
    intro f h x e
    have a := h x e
    apply replace (f:=fun y => -ambient f y) ⟨a.1.neg,a.2.neg⟩
    filter_upwards [near e] with y t
    rw [atPoint _ t,atPoint _ t]
    rfl
  add_mem' := by
    intro f g h s x e
    have a := h x e
    have b := s x e
    apply replace (f:=fun y => ambient f y+ambient g y) ⟨a.1.add b.1,a.2.add b.2⟩
    filter_upwards [near e] with y t
    rw [atPoint _ t,atPoint _ t,atPoint _ t]
    rfl
  mul_mem' := by
    intro f g h s x e
    have a := h x e
    have b := s x e
    apply replace (f:=fun y => ambient f y*ambient g y) ⟨a.1.mul b.1,a.2.mul b.2⟩
    filter_upwards [near e] with y t
    rw [atPoint _ t,atPoint _ t,atPoint _ t]
    rfl

def cut (h : Ω ≤ Ψ) : functions Ψ →+* functions Ω where
  toFun f := ⟨fun x => f.val ⟨x.val,h x.property⟩,by
    intro x t
    exact byAgreement f.property t (h t) (fun _ _ _ => rfl)⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end
end KSOctet