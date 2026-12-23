module

public import StructureCompetition.Intrinsic.TraceMaps

/-! Concatenating two semialgebraic homotopies preserves the exact graph property. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Geometric
open RealProjection SemiGeometry
variable {X Y Z E F G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {e : X → E} {a : Y → F} {b : Z → G}

lemma Motion.join [FiniteDimensional ℝ F] {f g h : X → Y} (he : Function.Injective e)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (m : Motion e a f g) (n : Motion e a g h) : Motion e a f h := by
  obtain ⟨u,hu,u₀,u₁⟩ := m
  obtain ⟨v,hv,v₀,v₁⟩ := n
  let U : (⟨f,hf⟩ : C(X,Y)).Homotopy ⟨g,hg⟩ :=
    { toFun := u
      continuous_toFun := hu.cont
      map_zero_left := u₀
      map_one_left := u₁ }
  let V : (⟨g,hg⟩ : C(X,Y)).Homotopy ⟨h,hh⟩ :=
    { toFun := v
      continuous_toFun := hv.cont
      map_zero_left := v₀
      map_one_left := v₁ }
  let W := (ℝ × E) × F
  have t : IsPoly (fun z : W => z.1.1) := (PMap.fst.comp PMap.fst).scalar
  have x : PMap (fun z : W => z.1.2) := PMap.snd.comp PMap.fst
  have y : PMap (fun z : W => z.2) := PMap.snd
  have first := ((IsPoly.const 2).mul t).as_map
  have last := (((IsPoly.const 2).mul t).sub (IsPoly.const 1)).as_map
  have cut := t.le (IsPoly.const (1/2))
  have one := cut.and (hu.graph.preimage ((first.prod x).prod y))
  have two := cut.neg.and (hv.graph.preimage ((last.prod x).prod y))
  refine ⟨U.trans V,Trace.of_relation (U.trans V).continuous hu.domain (one.or two) ?_,
    (U.trans V).map_zero_left,(U.trans V).map_one_left⟩
  intro z w
  rw [ContinuousMap.Homotopy.trans_apply]
  dsimp only [clock]
  split
  next hz =>
    simp only [hz,true_and,not_true_eq_false,false_and,or_false]
    constructor
    · rintro ⟨⟨r,p⟩,eq,hw⟩
      obtain ⟨ht,hp⟩ := Prod.mk.inj eq
      have e' : (r,p) = (⟨2*z.1, (unitInterval.mul_pos_mem_iff zero_lt_two).2
          ⟨z.1.property.1,hz⟩⟩,z.2) := Prod.ext (Subtype.ext ht) (he hp)
      exact (congrArg (a ∘ u) e'.symm).trans hw
    exact fun hw => ⟨_,rfl,hw⟩
  next hz =>
    simp only [hz,false_and,not_false_eq_true,true_and,false_or]
    constructor
    · rintro ⟨⟨r,p⟩,eq,hw⟩
      obtain ⟨ht,hp⟩ := Prod.mk.inj eq
      have e' : (r,p) = (⟨2*z.1-1, unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.mp hz).le,z.1.property.2⟩⟩,z.2) := Prod.ext (Subtype.ext ht) (he hp)
      exact (congrArg (a ∘ v) e'.symm).trans hw
    exact fun hw => ⟨_,rfl,hw⟩

end Geometric

end
end StructureCompetition.Intrinsic
