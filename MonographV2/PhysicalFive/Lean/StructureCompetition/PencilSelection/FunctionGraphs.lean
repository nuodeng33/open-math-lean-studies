module

public import StructureCompetition.PencilSelection.DistanceComparison
public import StructureCompetition.RealProjection.Quantifiers

/-!
# Semialgebraic function graphs for coefficient computations

PAIR-OBSTRUCTION.md §5. All graph compositions quantify over
finite-dimensional real vectors. Arithmetic uses the graph of
total inverse, so the maps need no domain clauses before imposing
their pivot and head tests.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

variable {E F G U : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  [AddCommGroup U] [Module ℝ U]

def SMap (f : E → F) := Semi (fun z : E × F => f z.1 = z.2)

theorem SMap.test {f : E → F} (h : SMap f)
    {p : U → E} {q : U → F} (hp : PMap p) (hq : PMap q) :
    Semi (fun u => f (p u) = q u) :=
  Semi.preimage h (hp.prod hq)

theorem SMap.preimage {f : E → F} (h : SMap f)
    {p : U → E} (hp : PMap p) : SMap (fun u => f (p u)) :=
  h.test (hp.comp PMap.fst) PMap.snd

theorem SMap.pull [FiniteDimensional ℝ F] {f : E → F} (h : SMap f)
    {P : F → Prop} (hp : Semi P) : Semi (fun x => P (f x)) := by
  have hg : Semi (fun z : E × F => f z.1 = z.2 ∧ P z.2) :=
    Semi.and h (hp.preimage PMap.snd)
  exact hg.exists_vector.congr (by simp)

theorem SMap.comp [FiniteDimensional ℝ F] {f : E → F} {g : F → G}
    (hg : SMap g) (hf : SMap f) : SMap (fun y => g (f y)) := by
  have he : Semi (fun z : (E × G) × F => f z.1.1 = z.2 ∧ g z.2 = z.1.2) :=
    (hf.test (U := (E × G) × F) (PMap.fst.comp PMap.fst) PMap.snd).and
      (hg.test (U := (E × G) × F) PMap.snd (PMap.snd.comp PMap.fst))
  exact he.exists_vector.congr (by simp)

theorem SMap.pair {f : E → F} {g : E → G} (hf : SMap f) (hg : SMap g) :
    SMap (fun x => (f x,g x)) := by
  have he : Semi (fun z : E × (F × G) => f z.1 = z.2.1 ∧ g z.1 = z.2.2) :=
    (hf.test (U := E × (F × G)) PMap.fst (PMap.fst.comp PMap.snd)).and (hg.test (U := E × (F × G)) PMap.fst (PMap.snd.comp PMap.snd))
  exact he.congr (fun _ => by simp only [Prod.ext_iff])

theorem smap_poly {f : E → ℝ} (hf : IsPoly f) : SMap f :=
  (hf.comp PMap.fst).eq PMap.snd.scalar

theorem smap_polynomial [FiniteDimensional ℝ F] {f : E → F} (hf : PMap f) : SMap f := by
  let e := Module.finBasis ℝ F
  have he : Semi (fun z : E × F => ∀ i, e.coord i (f z.1) = e.coord i z.2) :=
    Semi.all_finite (p := fun i (z : E × F) => e.coord i (f z.1) = e.coord i z.2)
      (fun i => ((hf (e.coord i)).comp PMap.fst).eq (PMap.snd (e.coord i)))
  refine he.congr ?_
  intro z
  exact ⟨fun h => e.repr.injective (Finsupp.ext h),fun h i => congrArg (e.coord i) h⟩

variable {f g : E → ℝ}

theorem SMap.add (hf : SMap f) (hg : SMap g) : SMap (fun x => f x + g x) :=
  (smap_poly (PMap.fst.scalar.add PMap.snd.scalar)).comp (hf.pair hg)

theorem SMap.mul (hf : SMap f) (hg : SMap g) : SMap (fun x => f x * g x) :=
  (smap_poly (PMap.fst.scalar.mul PMap.snd.scalar)).comp (hf.pair hg)

theorem smap_inv : SMap (fun x : ℝ => x⁻¹) := by
  have a : IsPoly (fun z : ℝ × ℝ => z.1) := PMap.fst.scalar
  have b : IsPoly (fun z : ℝ × ℝ => z.2) := PMap.snd.scalar
  have h := (a.zero.and b.zero).or ((a.mul b).eq (.const 1))
  refine h.congr ?_
  intro z
  by_cases hz : z.1 = 0
  · simp [hz,eq_comm]
  rw [or_iff_right (fun hh => hz hh.1)]
  exact ⟨fun h => (inv_eq_of_mul_eq_one_right h),fun h => by rw [← h,mul_inv_cancel₀ hz]⟩

theorem TrialScalar.smap {x : TrialSpace} {f : TrialSpace → ℝ}
    (h : TrialScalar x f) : SMap f := by
  induction h with
  | const => exact smap_poly (.const _)
  | linear l => exact smap_poly (.linear l.toLinearMap)
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | inv _ _ hf => exact smap_inv.comp hf

end
end StructureCompetition.PencilSelection
