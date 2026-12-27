module

public import StructureCompetition.PencilSelection.Directional
public import StructureCompetition.SharedReadout.Norms
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The ordinary coefficient space and the actual readout families

SHARED-READOUT.md §3 and ONE-DIRECTION-SHARED.md, opening.
For six gates all 65 coefficients suffice and no truncation occurs.
For larger budgets we first impose the degree bound on the output
polynomials themselves, without deleting any higher coefficients.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module SharedReadout
open scoped Polynomial
noncomputable section

abbrev Ambient := EuclideanSpace ℝ (Fin 65)

def coefficients : ℝ[X] →ₗ[ℝ] Ambient where
  toFun p := WithLp.toLp 2 (fun i : Fin 65 => p.coeff i.val)
  map_add' f g := by ext i; exact coeff_add f g i.val
  map_smul' a f := by
    ext i
    change (a • f).coeff i.val = a * f.coeff i.val
    rw [smul_eq_C_mul,coeff_C_mul]

abbrev image (V : Reg) := V.map coefficients

def cut (V : Reg) := V ⊓ degreeLE ℝ (↑(64:ℕ))

def programs (n : ℕ) : Set (Space Ambient) :=
  {S | ∃ V, Program initial n V ∧ image (cut V) = S}

def startsWith (P : Prefix) : Set (Space Ambient) :=
  {S | ∃ V, Program P.V 2 V ∧ image V = S}

def retains (P : Prefix) : Set (Space Ambient) :=
  {S ∈ programs 6 | image P.V ≤ S}

def markedPrograms (P : Prefix) : Set (Space Ambient) :=
  {S | ∃ F G, separated P F G 0 ∧ image (P.plane F G) = S}

variable {U V : Reg} {p q : ℝ[X]}

theorem coefficients_injective (hp : p.natDegree ≤ 64) (hq : q.natDegree ≤ 64)
    (he : coefficients p = coefficients q) : p = q := by
  ext n
  by_cases hn : n < 65
  · exact congrArg (fun z : Ambient => z ⟨n,hn⟩) he
  have hh : 64 < n := by omega
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hh),
    coeff_eq_zero_of_natDegree_lt (hq.trans_lt hh)]

theorem image_dimension (h : bounded V 64) : finrank ℝ (image V) = finrank ℝ V := by
  rw [image,← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ?_
  intro p q he
  exact Subtype.ext (coefficients_injective (h _ p.property) (h _ q.property) he)

theorem image_order (hu : bounded U 64) (hv : bounded V 64) :
    image U ≤ image V ↔ U ≤ V := by
  refine ⟨?_,Submodule.map_mono⟩
  intro h p hp
  obtain ⟨q,hq,he⟩ := Submodule.mem_map.mp (h (Submodule.mem_map.mpr ⟨p,hp,rfl⟩))
  rwa [← coefficients_injective (hv _ hq) (hu _ hp) he]

theorem cut_eq (h : bounded V 64) : cut V = V :=
  inf_eq_left.mpr fun p hp => mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (h p hp))

theorem six_iff (S : Space Ambient) :
    S ∈ programs 6 ↔ ∃ V, Program initial 6 V ∧ image V = S := by
  constructor
  · rintro ⟨V,hV,rfl⟩
    exact ⟨V,hV,by rw [cut_eq (program_degree hV)]⟩
  rintro ⟨V,hV,rfl⟩
  exact ⟨V,hV,by rw [cut_eq (program_degree hV)]⟩

theorem six_dimension {S : Space Ambient} (h : S ∈ programs 6) :
    finrank ℝ S ≤ 8 := by
  obtain ⟨V,hV,rfl⟩ := (six_iff S).mp h
  rw [image_dimension (program_degree hV)]
  exact program_dimension hV

variable (P : Prefix) {F G : ℝ[X]}

theorem marked_starts : markedPrograms P ⊆ startsWith P := by
  rintro _ ⟨F,G,hs,rfl⟩
  exact ⟨_,program_separated P hs,rfl⟩

theorem starts_retains : startsWith P ⊆ retains P := by
  rintro _ ⟨V,hV,rfl⟩
  exact ⟨(six_iff _).mpr ⟨_,compose_program (program_V P) hV,rfl⟩,
    Submodule.map_mono (program_contains hV)⟩

theorem retains_six : retains P ⊆ programs 6 := fun _ h => h.1

theorem bounded_plane (hf : F.natDegree = 24) (hg : G.natDegree = 20) :
    bounded (P.plane F G) 64 :=
  bounded_augment (bounded_augment (bounded_mono (bounded_V P) (by decide))
    (hg.le.trans (by decide))) (hf.le.trans (by decide))

theorem prefix_dimension : finrank ℝ (image P.V) = 6 :=
  (image_dimension (bounded_mono (bounded_V P) (by decide))).trans (rank_V P)

theorem plane_dimension (hf : F.natDegree = 24) (hg : G.natDegree = 20) :
    finrank ℝ (image (P.plane F G)) = 8 :=
  (image_dimension (bounded_plane P hf hg)).trans (rank_plane P hf hg)

theorem codimension_two (hf : F.natDegree = 24) (hg : G.natDegree = 20) :
    finrank ℝ (image P.V) + 2 = finrank ℝ (image (P.plane F G)) := by
  rw [prefix_dimension,plane_dimension P hf hg]

theorem contains_seven (h : ∃ S, Program initial 7 S ∧ P.plane F G ≤ S)
    (hf : F.natDegree = 24) (hg : G.natDegree = 20) :
    ∃ S ∈ programs 7, image (P.plane F G) ≤ S := by
  obtain ⟨V,hV,hp⟩ := h
  refine ⟨_,⟨V,hV,rfl⟩,Submodule.map_mono (le_inf hp ?_)⟩
  intro p hmem
  exact mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (bounded_plane P hf hg p hmem))

end
end StructureCompetition.PencilSelection
