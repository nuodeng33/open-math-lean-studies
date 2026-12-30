import KSFullSectionsModule

namespace KSSections
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable {U W Y : Open} {S : Model M} {T : Model N}
  {A : Weight M} {B : Weight N} {i j : ℤ}

variable {I : Type} (O : I → Open) (inc : ∀ i, O i ≤ U)
   (s : ∀ j, degree (O j) S A i)

def compatible :=
  ∀ j k (z : V) (u : z ∈ O j) (v : z ∈ O k), (s j).val ⟨z,u⟩=(s k).val ⟨z,v⟩

theorem sheaf (e : ∀ z ∈ U, ∃ j, z ∈ O j) (w : compatible O s) :
    ∃! f : degree U S A i, ∀ j, restrict (inc j) f = s j := by
  have p (x : U) : ∃ j, x.val ∈ O j := e x.val x.property
  choose j v using p
  let f : U → M := fun x => (s (j x)).val ⟨x.val,v x⟩
  have h : f ∈ degree U S A i := by
    refine ⟨fun x => (s (j x)).property.1 _,?_⟩
    intro z q
    let m := j ⟨z,q⟩
    apply S.equal ((s m).property.2 z (v ⟨z,q⟩))
    filter_upwards [(O m).isOpen.mem_nhds (v ⟨z,q⟩)] with y d
    rw [inside (O m) _ d,inside U _ (inc m d)]
    exact w m (j ⟨y,inc m d⟩) y _ _
  refine ⟨⟨f,h⟩,?_,?_⟩
  · intro k
    apply Subtype.ext
    funext z
    exact w (j ⟨z.val,inc k z.property⟩) k z.val _ _
  intro g a
  apply Subtype.ext
  funext z
  exact congrFun (congrArg Subtype.val (a (j z))) ⟨z.val,v z⟩

end
end KSSections