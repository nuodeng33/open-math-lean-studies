module

public import StructureCompetition.PencilSelection.SevenProjection

/-!
# Exact identification of the seven-product same-degree image

PAIR-OBSTRUCTION.md §6. Equating all 129 requested entries
ensures that a realized vector is the target polynomial itself.
The last step uses the automatic degree bound, never a cap
imposed on an intermediate multiplication.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection MeasureTheory

def targetPoly (x : Target44) := unpack x.val

theorem target_rows (x : Target44) : (targetPoly x).natDegree ≤ 44 ∧
    coefficients (targetPoly x) = x.val := by
  obtain ⟨p,hp,he⟩ := Submodule.mem_map.mp x.property
  have h := below_iff.mp hp
  rw [targetPoly,← he,unpack_coefficients (h.trans (by decide))]
  exact ⟨h,rfl⟩

theorem target_coeff (j : ℕ) : IsPoly (fun x : Target44 => (targetPoly x).coeff j) := by
  by_cases hj : j < 65
  · simp only [targetPoly,coeff_unpack,dite_eq_left hj]
    exact .linear ((EuclideanSpace.proj (𝕜 := ℝ) (⟨j,hj⟩ : Fin 65)).toLinearMap.comp
      (image (belowRow 44)).subtype)
  simp only [targetPoly,coeff_unpack,dite_eq_right hj]
  exact .const _

theorem seven_injective {p q : ℝ[X]} (hp : p.natDegree ≤ 128) (hq : q.natDegree ≤ 128)
    (h : sevenPack p = sevenPack q) : p = q := by
  ext j
  by_cases hj : j < 129
  · exact congrFun h ⟨j,hj⟩
  have he : 128 < j := by omega
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt he),coeff_eq_zero_of_natDegree_lt (hq.trans_lt he)]

theorem allTargets_iff (x : Target44) : x ∈ allTargets ↔
    (targetPoly x).coeff 44 ≠ 0 ∧ ∃ y : Unit → SevenWindow, Readable 7 y ∧
      ∀ j : Fin 129, y () j = (targetPoly x).coeff j.val := by
  constructor
  · rintro ⟨p,hd,⟨V,hV,hv⟩,he⟩
    have hh : targetPoly x = p := by rw [targetPoly,← he,unpack_coefficients
      (hd.trans_le (by decide : 44 ≤ 64))]
    rw [hh]
    have hn : p ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hd; omega
    refine ⟨?_,fun _ => sevenPack p,⟨V,hV,fun _ => ⟨p,hv,rfl⟩⟩,fun _ => rfl⟩
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  rintro ⟨hn,y,⟨V,hV,h⟩,he⟩
  obtain ⟨p,hp,hy⟩ := h ()
  have heq := seven_injective (show p.natDegree ≤ 128 from program_degree hV _ hp)
    ((target_rows x).1.trans (by decide)) (hy.trans (funext he))
  exact ⟨targetPoly x,natDegree_eq_of_le_of_coeff_ne_zero (target_rows x).1 hn,
    ⟨V,hV,heq ▸ hp⟩,(target_rows x).2⟩

set_option maxRecDepth 4096 in
theorem semi_allTargets : Semi (fun x => x ∈ allTargets) := by
  have he (j : Fin 129) : Semi (fun z : Target44 × (Unit → SevenWindow) =>
      z.2 () j = (targetPoly z.1).coeff j.val) :=
    (((PMap.proj j).comp ((PMap.proj ()).comp PMap.snd)).scalar).eq
      ((target_coeff j.val).comp PMap.fst)
  have hu := Semi.all_finite (p := fun (j : Fin 129) (z : Target44 × (Unit → SevenWindow)) =>
    z.2 () j = (targetPoly z.1).coeff j.val) he
  have hm : Semi (fun z : Target44 × (Unit → SevenWindow) => Readable 7 z.2) :=
    (semi_readable 7).preimage PMap.snd
  exact ((target_coeff 44).zero.neg.and (hm.and hu).exists_vector).congr
    (fun x => (allTargets_iff x).symm)

theorem full_zero_ae (h : fullError = 0) :
    ∀ᵐ x ∂(volume : Measure Target44), x ∈ allTargets :=
  (semi_dense_interior volume semi_allTargets (full_dense_iff.mp h)).mono
    (fun _ hx => interior_subset hx)

end
end StructureCompetition.PencilSelection
