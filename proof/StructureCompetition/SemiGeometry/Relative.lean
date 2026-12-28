module

public import StructureCompetition.SemiGeometry.Dense

/-! Relative neighborhoods, closure and interior as semialgebraic predicates. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {S L : Set E}

lemma within_gap {x : E} :
    S ∈ 𝓝[L] x ↔ ∃ r > (0:ℝ), ∀ y, y ∈ L → gap y x < r → y ∈ S := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  constructor
  · rintro ⟨V,hv,hi⟩
    obtain ⟨r,hr,hh⟩ := gap_small hv
    exact ⟨r,hr,fun y hy h => hi ⟨hh y h,hy⟩⟩
  rintro ⟨r,hr,hh⟩
  exact ⟨_,gap_nhds hr,fun y hy => hh y hy.2 hy.1⟩

omit [FiniteDimensional ℝ F] in
theorem semi_within {x : F → E} {A : F → Set E}
    (hl : Semi (fun y => y ∈ L)) (hx : PMap x)
    (ha : Semi (fun z : F × E => z.2 ∈ A z.1)) :
    Semi (fun u => A u ∈ 𝓝[L] x u) := by
  let W := (F × ℝ) × E
  have hu : PMap (fun w : W => w.1.1) := PMap.fst.comp PMap.fst
  have hr : IsPoly (fun w : W => w.1.2) := (PMap.snd.comp PMap.fst).scalar
  have hy : PMap (fun w : W => w.2) := PMap.snd
  have h := (hl.preimage hy).imp
    ((semi_gap hy (hx.comp hu) hr).imp (ha.preimage (hu.prod hy)))
  have he := (PMap.snd.scalar.positive.and h.forall_vector).exists_real
  exact he.congr (fun u => (within_gap (S := A u) (x := x u) (L := L)).symm)

omit [FiniteDimensional ℝ F] in
theorem semi_nhds {x : F → E} {A : F → Set E}
    (hx : PMap x) (ha : Semi (fun z : F × E => z.2 ∈ A z.1)) :
    Semi (fun u => A u ∈ 𝓝 (x u)) := by
  have h : Semi (fun y : E => y ∈ (univ : Set E)) := Semi.const True
  simpa only [nhdsWithin_univ] using semi_within h hx ha

theorem semi_closure (h : Semi (fun y => y ∈ S)) :
    Semi (fun y => y ∈ closure S) := by
  have hh := semi_nhds (A := fun _ : E => Sᶜ) PMap.id (h.neg.preimage PMap.snd)
  exact hh.neg.congr (fun _ => mem_closure_iff_frequently.symm)

theorem semi_interior (h : Semi (fun y => y ∈ S)) :
    Semi (fun y => y ∈ interior S) :=
  (semi_nhds (A := fun _ : E => S) PMap.id (h.preimage PMap.snd)).congr
    (fun _ => mem_interior_iff_mem_nhds.symm)

end

end StructureCompetition.SemiGeometry
