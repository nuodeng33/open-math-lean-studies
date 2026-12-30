import KSFullOffKoszulRegular

namespace KSOffKoszul
open Filter Topology KSKoszul KSHomotopy KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSConeRows (Family)
open KSDeflate (onePlain doublePlain)
open KSSlot (single paired position)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {p : V} {ρ : V → V} {a b c d : V → ℂ}

variable (t : ContDiff ℂ ω ρ)

include t in
theorem first (b : Bool) (h : KSUniform.labels (ρ p) b=∅) :
    Nonempty (Family p (KSSlot.single M) (fun z => onePlain b M (ρ z))) := by
  obtain ⟨r,s,e,u,w⟩ := KSLiftBezout.first t p b h
  refine ⟨⟨fun z j => lower (r z j) (s z j),fun z j => lowers _ _,?_,?_⟩⟩
  · filter_upwards [e,u] with z m n j x
    exact oneGood (m j) (n j) x
  filter_upwards [w] with z a' j x
  let f := KSBlock.residual (ρ z) b j
  change D f (lower (r z j) (s z j) x) + lower (r z j) (s z j) (D f x)=x
  have v : f.1 * r z j + f.2 * s z j=1 := a' j
  rw [contraction,v,one_smul]

include t in
theorem pair (h : KSUniform.both (ρ p)=∅) :
    Nonempty (Family p (KSSlot.paired ℂ) (fun z => doublePlain (ρ z))) := by
  obtain ⟨r,s,u,v,a',b',c',d',w⟩ := KSLiftBezout.pair t p h
  refine ⟨⟨fun z j => two (r z j) (s z j) (u z j) (v z j),fun z j => lowersPair _ _ _ _,
    ?_,?_⟩⟩
  · filter_upwards [a',b',c',d'] with z m n e g j x
    exact twoGood (m j) (n j) (e j) (g j) x
  filter_upwards [w] with z k j x
  let f := KSSingle.coords false (KSPlane.reset j (ρ z))
  let g := KSSingle.coords true (KSPlane.reset j (ρ z))
  let H := two (M:=ℂ) (r z j) (s z j) (u z j) (v z j)
  change product f g (H x) + H (product f g x)=x
  have q : f.1 * r z j + f.2 * s z j + (g.1 * u z j + g.2 * v z j)=1 := k j
  unfold H
  rw [KSHomotopy.combined,q,one_smul]

end
end KSOffKoszul