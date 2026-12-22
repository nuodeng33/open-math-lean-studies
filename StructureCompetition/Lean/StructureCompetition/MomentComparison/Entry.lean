module

public import StructureCompetition.MomentComparison.CostTests

/-! Adjoining one real cost coordinate to each conic generator. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

abbrev Entry (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :=
  ((Sym E →ₗ[ℝ] Sym F) × ℝ) × ℝ × E × ℝ

def Valid (A : Family E F) (z : Entry E F) :=
  z.1 ∈ A ∧ 0 ≤ z.2.1 ∧ ‖z.2.2.1‖ = 1 ∧ mass z.1.1 = z.2.2.2

def contribution (z : Entry E F) : Triple F :=
  (z.2.1 • z.1.1 (atom z.2.2.1),z.2.1*z.1.2,z.2.1*z.2.2.2)

variable {A : Family E F} {Y : Triple F}

theorem semi_valid (ha : Semi (fun z => z ∈ A)) : Semi (Valid A) :=
  (ha.preimage PMap.fst).and (((IsPoly.const 0).le (PMap.fst.comp PMap.snd).scalar).and
    ((semi_unit (PMap.fst.comp (PMap.snd.comp PMap.snd))).and
      (semi_mass_eq (PMap.fst.comp PMap.fst) (PMap.snd.comp (PMap.snd.comp PMap.snd)).scalar)))

theorem poly_contribution : PMap (contribution (E := E) (F := F)) := by
  have hw : IsPoly (fun z : Entry E F => z.2.1) := (PMap.fst.comp PMap.snd).scalar
  have hx : PMap (fun z : Entry E F => z.2.2.1) := PMap.fst.comp (PMap.snd.comp PMap.snd)
  have hΦ : PMap (fun z : Entry E F => z.1.1) := PMap.fst.comp PMap.fst
  exact (PMap.smul hw (hΦ.eval (poly_atom.comp hx))).prod
    ((hw.mul (PMap.snd.comp PMap.fst).scalar).as_map.prod
      (hw.mul (PMap.snd.comp (PMap.snd.comp PMap.snd)).scalar).as_map)

lemma realize_entries {n : ℕ} :
    Realizes A Y n ↔ ∃ z : Fin n → Entry E F,
      (∀ i, Valid A (z i)) ∧ ∑ i, contribution (z i) = Y := by
  constructor
  · rintro ⟨Φ,b,w,x,ha,hw,hx,hY,hd,hc⟩
    refine ⟨fun i => ((Φ i,b i),w i,x i,mass (Φ i)),fun i => ⟨ha i,hw i,hx i,rfl⟩,?_⟩
    apply Prod.ext
    · rw [Prod.fst_sum]; exact hY
    rw [Prod.snd_sum]
    exact Prod.ext (by rw [Prod.fst_sum]; exact hd) (by rw [Prod.snd_sum]; exact hc)
  rintro ⟨z,hz,rfl⟩
  refine ⟨fun i => (z i).1.1,fun i => (z i).1.2,fun i => (z i).2.1,fun i => (z i).2.2.1,
    fun i => (hz i).1,fun i => (hz i).2.1,fun i => (hz i).2.2.1,?_,?_,?_⟩
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum,Prod.fst_sum]; rfl
  rw [Prod.snd_sum,Prod.snd_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [(hz i).2.2.2]; rfl

end

end StructureCompetition.MomentComparison
