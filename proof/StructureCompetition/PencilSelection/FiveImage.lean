module

public import StructureCompetition.PencilSelection.FiveParameters

/-!
# A polynomial vanishing on the closed five-gate image

PENCIL-SELECTION.md §4. Express realizability by polynomial output
constraints before projection. These include every row above the
intended degree, up to the automatic degree bound.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory RealProjection

def fiveEntry (x : FiveVector) (j : ℕ) := if h : j < 25 then x ⟨j,h⟩ else 0

theorem five_entry_rows {p : ℝ[X]} (hd : p.natDegree ≤ 24) (j : ℕ) :
    fiveEntry (fiveRows p) j = p.coeff j := by
  unfold fiveEntry
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)).symm

theorem five_image_iff (x : FiveVector) : x ∈ fiveImage ↔
    x 24 ≠ 0 ∧ ∃ y : Unit → SevenWindow, Readable 5 y ∧
      ∀ j : Fin 129, y () j = fiveEntry x j.val := by
  constructor
  · rintro ⟨p,hd,⟨V,hV,hv⟩,rfl⟩
    have hn : p ≠ 0 := by intro hz;rw [hz,natDegree_zero] at hd;omega
    refine ⟨?_,fun _ => sevenPack p,⟨V,hV,fun _ => ⟨p,hv,rfl⟩⟩,
      fun j => (five_entry_rows hd.le j.val).symm⟩
    change p.coeff 24 ≠ 0
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  rintro ⟨hn,y,⟨V,hV,h⟩,he⟩
  obtain ⟨p,hp,hy⟩ := h ()
  have hr (j : ℕ) : p.coeff j = fiveEntry x j := by
    by_cases hj : j < 129
    · exact (congrFun hy ⟨j,hj⟩).trans (he _)
    have hd := program_degree hV _ hp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),
      fiveEntry,dite_eq_right (by omega)]
  have hd : p.natDegree ≤ 24 := natDegree_le_iff_coeff_eq_zero.mpr
    fun j hj => by rw [hr,fiveEntry,dite_eq_right (by omega)]
  have hm : p.coeff 24 ≠ 0 := by rw [hr];exact hn
  refine ⟨p,natDegree_eq_of_le_of_coeff_ne_zero hd hm,⟨V,hV,hp⟩,?_⟩
  funext j
  rw [fiveRows,hr,fiveEntry,dite_eq_left j.isLt]

theorem five_entry_poly (j : ℕ) : IsPoly (fun x => fiveEntry x j) := by
  unfold fiveEntry
  by_cases hj : j < 25
  · simp only [dite_eq_left hj]
    exact (PMap.proj (⟨j,hj⟩ : Fin 25)).scalar
  simp only [dite_eq_right hj]
  exact .const _

set_option maxRecDepth 4096 in
theorem semi_fiveImage : Semi (fun x => x ∈ fiveImage) := by
  have he (j : Fin 129) : Semi (fun z : FiveVector × (Unit → SevenWindow) =>
      z.2 () j = fiveEntry z.1 j.val) :=
    (((PMap.proj j).comp ((PMap.proj ()).comp PMap.snd)).scalar).eq
      ((five_entry_poly j.val).comp PMap.fst)
  have hu := Semi.all_finite (p := fun (j : Fin 129) (z : FiveVector × (Unit → SevenWindow)) =>
    z.2 () j = fiveEntry z.1 j.val) he
  have hm : Semi (fun z : FiveVector × (Unit → SevenWindow) => Readable 5 z.2) :=
    (semi_readable 5).preimage PMap.snd
  have ha : IsPoly (fun x : FiveVector => x 24) := (PMap.proj 24).scalar
  exact (ha.zero.neg.and (hm.and hu).exists_vector).congr (fun x => (five_image_iff x).symm)

theorem five_thin : interior fiveImage = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨_,h₁,h₂⟩ := ((mem_closure_iff_frequently.mp
    (Measure.dense_of_ae five_independent x)).and_eventually (isOpen_interior.mem_nhds hx)).exists
  exact five_dependent (interior_subset h₂) h₁

theorem five_polynomial :
    ∃ f : FiveVector → ℝ, IsPoly f ∧ (∀ᵐ x ∂volume, f x ≠ 0) ∧
      ∀ x ∈ closure fiveImage, f x = 0 :=
  thin_zero volume semi_fiveImage five_thin

end
end StructureCompetition.PencilSelection
