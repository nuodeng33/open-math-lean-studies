module

public import StructureCompetition.PencilSelection.PolynomialRows

/-!
# The active set and its translated output graph are semialgebraic

PAIR-OBSTRUCTION.md §6. The last translation is described by
forty-five input coefficients. Its finite extension outside the
degree strip is immaterial, and its agreement on all active
parameters is checked explicitly.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

theorem polar_rows : ParamRows parameterF ∧ ParamRows parameterG ∧ ParamRows parameterW := by
  have hm : ParamRows parameterM :=
    parameter_slots (coordinate 8) (coordinate 9) (coordinate 10) (coordinate 11)
  have hr : ParamRows parameterR :=
    parameter_slots (.const 1) (coordinate 12) (coordinate 13) (coordinate 14)
  have hn : ParamRows parameterN :=
    parameter_slots (coordinate 15) (coordinate 16) (coordinate 17) (coordinate 18)
  have hk : ParamRows parameterK :=
    parameter_slots (coordinate 19) (coordinate 20) (coordinate 21) (coordinate 22)
  have ha : ParamRows parameterA :=
    ((parameter_twelve.add hm).square.sub hn.square).add
      ((hr.square.sub hk.square).scale ((coordinate 23).pow 2))
  have hb : ParamRows parameterB := ((parameter_twelve.add hm).mul hr).sub (hn.mul hk)
  have hu : ParamRows parameterU := parameter_old (coordinate 25) (coordinate 26) (coordinate 27)
    (coordinate 28) (coordinate 29) (coordinate 30)
  have hv : ParamRows parameterV := parameter_old (coordinate 31) (coordinate 32) (coordinate 33)
    (coordinate 34) (coordinate 35) (coordinate 36)
  have hw : ParamRows parameterW := parameter_old (coordinate 37) (coordinate 38) (coordinate 39)
    (coordinate 40) (coordinate 41) (coordinate 42)
  exact ⟨(ha.add (hb.scale (coordinate 24))).add hu,hb.add hv,hw⟩

theorem base_rows : ParamRows parameterBase :=
  ((polar_rows.1.mul polar_rows.2.1).scale (coordinate 43)).add polar_rows.2.2

theorem vector_graph {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → Ambient}
    (h : ∀ i : Fin 65, IsPoly (fun x => f x i)) : SMap f := by
  have he (i : Fin 65) : Semi (fun z : E × Ambient => f z.1 i = z.2 i) :=
    ((h i).comp PMap.fst).eq (PMap.snd (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)
  refine (Semi.all_finite (p := fun (i : Fin 65) (z : E × Ambient) => f z.1 i = z.2 i) he).congr ?_
  intro z
  refine ⟨fun hv => ?_,fun h i => congrArg (fun v : Ambient => v i) h⟩
  ext i
  exact hv i

theorem ParamRows.vector_graph {p : Parameters44 → ℝ[X]} (h : ParamRows p) :
    SMap (fun x => coefficients (p x)) :=
  PencilSelection.vector_graph (fun i => h i.val)

theorem semi_active : Semi Active44 := by
  have hp : SMap parameterPair := polar_rows.1.vector_graph.pair polar_rows.2.1.vector_graph
  exact (coordinate 23).positive.and ((coordinate 43).zero.neg.and
    (parameter_residue.zero.neg.and (hp.pull semi_usable)))

def translatedVector (x : Parameters44) : Ambient :=
  WithLp.toLp 2 (fun i : Fin 65 => ∑ j ∈ Finset.range (44-i.val+1),
    ((j+i.val).choose i.val : ℝ)*(parameterBase x).coeff (j+i.val)*(x 44)^j)

theorem translated_graph : SMap translatedVector := by
  apply vector_graph
  intro i
  exact IsPoly.sum (Finset.range (44-i.val+1)) (z := fun j (x : Parameters44) =>
    ((j+i.val).choose i.val : ℝ)*(parameterBase x).coeff (j+i.val)*(x 44)^j) (fun j _ =>
    ((IsPoly.const _).mul (base_rows (j+i.val))).mul ((coordinate 44).pow j))

theorem Active44.value {x : Parameters44} (h : Active44 x) :
    coefficients (parameterOutput x) = translatedVector x := by
  ext i
  exact translated_row h.degree.le _ i.val

end
end StructureCompetition.PencilSelection
