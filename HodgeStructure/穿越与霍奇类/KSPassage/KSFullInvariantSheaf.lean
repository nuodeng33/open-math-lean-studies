import KSFullInvariantLocal

namespace KSInvariant
open Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPatch (D W)
open KSOuter
open KSSections (Open)
open scoped Classical
variable {k : Fin 6} {Ω Ψ : Domain} {U : Open}

variable {I : Type} (O : I → Domain) (inc : ∀ j, O j ≤ Ω)
  (s : ∀ j, functions (O j))

def agrees :=
  ∀ j l (y : D) (u : y ∈ O j) (v : y ∈ O l), (s j).val ⟨y,u⟩=(s l).val ⟨y,v⟩

theorem sheaf (e : ∀ y ∈ Ω, ∃ j, y ∈ O j) (m : agrees O s) :
    ∃! f : functions Ω, ∀ j, cut (inc j) f = s j := by
  have p (x : Ω) : ∃ j, x.val ∈ O j := e x.val x.property
  choose j v using p
  let f : Ω → ℂ := fun x => (s (j x)).val ⟨x.val,v x⟩
  have h : pull 0 f ∈ KSSections.ring (above 0 Ω) := by
    intro z q
    let l := j (point 0 ⟨z,q⟩)
    have t : z ∈ above 0 (O l) := v (point 0 ⟨z,q⟩)
    apply ((includeAt 0 _ (s l)).property z t).congr
    filter_upwards [(above 0 (O l)).isOpen.mem_nhds t] with y d
    rw [KSSections.inside _ _ d,KSSections.inside _ _ (upper 0 (inc l) d)]
    exact m l (j (point 0 ⟨y,upper 0 (inc l) d⟩)) (planeMap 0 y) _ _
  refine ⟨⟨f,holOfPull h⟩,?_,?_⟩
  · intro l
    apply Subtype.ext
    funext y
    exact m (j ⟨y.val,inc l y.property⟩) l y.val _ _
  intro g a
  apply Subtype.ext
  funext y
  exact congrFun (congrArg Subtype.val (a (j y))) ⟨y.val,v y⟩

end
end KSInvariant