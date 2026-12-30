import KSFullOctetRing

namespace KSOctet
open Filter Topology KSPatch KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical
variable {Ω Ψ : Opened}

variable {I : Type} (O : I → Opened) (inc : ∀ j, O j ≤ Ω) (s : ∀ j, functions (O j))

def agrees :=
  ∀ j l (y : Points) (u : y ∈ O j) (v : y ∈ O l), (s j).val ⟨y,u⟩=(s l).val ⟨y,v⟩

theorem glue (e : ∀ y ∈ Ω, ∃ j, y ∈ O j) (m : agrees O s) :
    ∃! f : functions Ω, ∀ j, cut (inc j) f = s j := by
  have p (x : Ω) : ∃ j, x.val ∈ O j := e x.val x.property
  choose j v using p
  let f : Ω → ℂ := fun x => (s (j x)).val ⟨x.val,v x⟩
  have h : regular f := by
    intro z q
    let l := j ⟨project z,q⟩
    have t : project z ∈ O l := v ⟨project z,q⟩
    exact byAgreement (s l).property q t (fun y u w => m l (j ⟨y,u⟩) y w _)
  refine ⟨⟨f,h⟩,?_,?_⟩
  · intro l
    apply Subtype.ext
    funext y
    exact m (j ⟨y.val,inc l y.property⟩) l y.val _ _
  intro g a
  apply Subtype.ext
  funext y
  exact congrFun (congrArg Subtype.val (a (j y))) ⟨y.val,v y⟩

end
end KSOctet