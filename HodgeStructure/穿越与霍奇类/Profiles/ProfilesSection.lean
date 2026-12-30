import ProfilesTop

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

theorem piece {P X D : Type} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace D] {f : P → X} (q : D → P) (hq : Continuous q)
    (op : IsOpenMap (fun x : D =>
      (⟨f (q x),subset_closure (Set.mem_range_self (q x))⟩ : closure (range f)))) :
    range q ⊆ stableCore f := by
  let q' := Set.rangeFactorization q
  have hq' : Continuous q' := hq.subtype_mk _
  have sur : Function.Surjective q' := Set.rangeFactorization_surjective
  apply subset_stableCore_of_isOpenMap
  intro V hV
  let g := restrictToTarget f (range q)
  have e : g '' V = (g ∘ q') '' (q' ⁻¹' V) := by
    rw [image_comp,image_preimage_eq _ sur]
  rw [show restrictToTarget f (range q) = g from rfl,e]
  exact op _ (hV.preimage hq')

def lift (g : full S u)
    (v : {y : closure (range (out S)) // live (S u) y.val}) : Data S :=
  ⟨(u,v.val.val),active g v.property v.val.property⟩

theorem supported (g : full S u) (v : Data S)
    (h : state v = u) (q : live (S u) (out S v)) : v ∈ stableCore (out S) := by
  subst u
  have k : Continuous (lift g) := by
    exact (continuous_const.prodMk (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have o := (live_open (S (state v))).preimage
    (continuous_subtypeVal (p:=fun x => x ∈ closure (range (out S))))
  exact piece (f:=out S) (lift g) k o.isOpenMap_subtypeVal
    ⟨⟨⟨out S v,subset_closure (Set.mem_range_self v)⟩,q⟩,rfl⟩

end Profiles
