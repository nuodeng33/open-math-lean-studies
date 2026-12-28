module

public import StructureCompetition.PencilSelection.Coefficients

/-!
# Costs in the actual polynomial model

SHARED-READOUT.md §3. Adaptive exactness and the seven-gate
simultaneous upper bound use only the nonzero residual, square
membership and degree conditions. The strict lower bound is
equivalent to exclusion of the plane from the six-gate closure.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module SharedReadout Real
open scoped Polynomial
noncomputable section

/-- The algebraic input to the readout comparison. No global
degree-44 existence claim is built into these data. -/
structure Pencil where
  P : Prefix
  F : ℝ[X]
  G : ℝ[X]
  residual : P.h ≠ 0
  first_sq : F ∈ P.V * P.V
  second_sq : G ∈ P.V * P.V
  first_monic : F.Monic
  second_monic : G.Monic
  first_degree : F.natDegree = 24
  second_degree : G.natDegree = 20

abbrev Pencil.W (Q : Pencil) := image (Q.P.plane Q.F Q.G)
abbrev Pencil.old (Q : Pencil) := image Q.P.V

variable (Q : Pencil)

theorem target_inclusion : Q.old ≤ Q.W := Submodule.map_mono (V_le_plane _ _ _)

theorem target_rank : finrank ℝ Q.W = 8 :=
  plane_dimension Q.P Q.first_degree Q.second_degree

theorem target_codimension : finrank ℝ Q.old + 2 = finrank ℝ Q.W :=
  codimension_two Q.P Q.first_degree Q.second_degree

theorem through_start : extendsThrough Q.old Q.W (startsWith Q.P) := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hz
  have ha := individual Q.P Q.residual (plane_square Q.P Q.first_sq Q.second_sq hp)
  obtain ⟨V,hV,he⟩ := twoTwelves_program Q.P ha
  exact ⟨_,⟨V,hV,rfl⟩,Submodule.map_mono (program_contains hV),
    Submodule.mem_map.mpr ⟨p,he,rfl⟩⟩

theorem through_marked (h : selects Q.P Q.F Q.G) :
    extendsThrough Q.old Q.W (markedPrograms Q.P) := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨F,G,hg,_,hv,he⟩ := selected_six Q.P h hp 0
  exact ⟨_,⟨F,G,hg,rfl⟩,Submodule.map_mono hv,Submodule.mem_map.mpr ⟨p,he,rfl⟩⟩

theorem through_larger {A B : Set (Space Ambient)} (h : extendsThrough Q.old Q.W A)
    (hs : A ⊆ B) : extendsThrough Q.old Q.W B := by
  intro z hz
  obtain ⟨S,hS,hv,he⟩ := h z hz
  exact ⟨S,hs hS,hv,he⟩

theorem through_retained : extendsThrough Q.old Q.W (retains Q.P) :=
  through_larger Q (through_start Q) (starts_retains Q.P)

theorem through_all : extendsThrough Q.old Q.W (programs 6) :=
  through_larger Q (through_retained Q) (retains_six Q.P)

theorem adaptive_six : adaptive Q.W (programs 6) = 0 := adaptive_through (through_all Q)

theorem six_upper {k : ℕ} (hk : 0 < k) :
    width Q.W (programs 6) k ≤ sin (π / (2*k)) :=
  width_upper (target_inclusion Q) (target_codimension Q) (through_all Q) hk

theorem seven_contains : ∃ S ∈ programs 7, Q.W ≤ S :=
  contains_seven Q.P (simultaneously_seven Q.P Q.residual Q.first_sq Q.first_monic
    Q.first_degree Q.second_sq (by rw [Q.second_degree]; decide)) Q.first_degree Q.second_degree

theorem zero_seven {k : ℕ} (hk : 0 < k) : width Q.W (programs 7) k = 0 := by
  obtain ⟨S,hS,hs⟩ := seven_contains Q
  exact (width_zero_iff Q.W ⟨_,hS⟩ hk).mpr ⟨S,subset_grass _ hS,hs⟩

theorem six_closure_dimension {S : Space Ambient} (h : S ∈ grass (programs 6)) :
    finrank ℝ S ≤ 8 := by
  obtain ⟨T,hT,he,_⟩ := grass_iff_same_rank.mp h 1 zero_lt_one
  exact he.ge.trans (six_dimension hT)

theorem six_zero_iff {k : ℕ} (hk : 0 < k) :
    width Q.W (programs 6) k = 0 ↔ Q.W ∈ grass (programs 6) := by
  rw [width_zero_iff Q.W (family_exists (through_all Q)) hk]
  constructor
  · rintro ⟨S,hS,hs⟩
    have he := Submodule.eq_of_le_of_finrank_le hs
      ((six_closure_dimension hS).trans_eq (target_rank Q).symm)
    rwa [he]
  exact fun h => ⟨Q.W,h,le_rfl⟩

theorem six_positive (h : Q.W ∉ grass (programs 6)) : 0 < width Q.W (programs 6) 1 :=
  lt_of_le_of_ne (width_nonneg _ _ _) fun hz => h ((six_zero_iff Q one_pos).mp hz.symm)

theorem strict_penalty (h : Q.W ∉ grass (programs 6)) {k : ℕ} (hk : 0 < k) :
    adaptive Q.W (programs 6) = 0 ∧ 0 < width Q.W (programs 6) k ∧
      width Q.W (programs 6) 1 * sin (π / (2*k)) ≤ width Q.W (programs 6) k ∧
      width Q.W (programs 6) k ≤ sin (π / (2*k)) :=
  two_dimensional (target_inclusion Q) (target_codimension Q) (through_all Q)
    (six_positive Q h) hk

theorem all_norms (h : Q.W ∉ grass (programs 6)) (N : RealNorm Ambient) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k : ℕ, 0 < k →
      a / k ≤ normWidth N Q.W (programs 6) k ∧
      normWidth N Q.W (programs 6) k ≤ b / k :=
  reciprocal_order N (target_inclusion Q) (target_codimension Q) (through_all Q)
    (six_positive Q h)

end
end StructureCompetition.PencilSelection
