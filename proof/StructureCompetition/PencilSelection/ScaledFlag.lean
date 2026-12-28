module

public import StructureCompetition.PencilSelection.ProgramScale

/-!
# Recovering a normalized Grassmann limit after dilation

ONE-DIRECTION-SHARED.md §3. Extract one common subsequence of
projectors for the transformed programs. All outputs use the full
coefficient window, including powers above twenty-four.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared SharedReadout

variable {U W : Reg} [FiniteDimensional ℝ W] {S : ℕ → Reg} {r : ℝ}

theorem common_approach_grass (hs : ∀ n, Program initial 6 (S n))
    (hr : finrank ℝ (image U) = 8) (hu : ∀ f ∈ U, Approaches S f) :
    image U ∈ grass (programs 6) := by
  have hc : ∀ᶠ n in atTop, (image (S n)).starProjection ∈ projectors (programs 6) :=
    Eventually.of_forall fun n => subset_grass _ ((six_iff _).mpr ⟨_,hs n,rfl⟩)
  obtain ⟨A,hA,φ,hφ,ht⟩ := (projectors_compact _).tendsto_subseq' hc.frequently
  have hi : image U ≤ A.range := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,hm⟩ := hu p hp
    exact projector_limit_mem ht hφ.tendsto_atTop hq hm
  have ha := range_in_grass hA
  have he := Submodule.eq_of_le_of_finrank_le hi ((six_closure_dimension ha).trans_eq hr.symm)
  exact he.symm ▸ ha

theorem flag_after_dilation (D : MovingFlag 6 W) (hw : finrank ℝ W = 8)
    (hr : r ≠ 0) (hu : finrank ℝ (image U) = 8)
    (h : ∀ f ∈ U, dilate r 24 f ∈ W) : image U ∈ grass (programs 6) := by
  have he : limits (D.layer 6) = W := by
    apply eq_of_le_of_finrank_le (D.inside 6 (by decide))
    rw [hw]
    exact D.large 6 (by decide)
  choose S hs hm using fun n => (D.runs 6 (by decide) n).dilated r⁻¹
  refine common_approach_grass hs hu fun f hf => ?_
  have hf' : dilate r 24 f ∈ limits (D.layer 6) := by rw [he];exact h f hf
  obtain ⟨p,hp,hv⟩ := hf'
  have ht := hp.dilate r⁻¹ 24
  rw [dilate_back hr] at ht
  exact ⟨_,ht,hv.mono fun n hn => hm n 24 _ hn⟩

theorem IsolatedPair.scaled_flag {P : Prefix} {A G : ℝ[X]} (h : IsolatedPair P A G)
    (hr : r ≠ 0) (hw : finrank ℝ W = 8)
    (he : (scaledPrefix r P).plane (dilate r 24 A) (dilate r 20 G) ≤ W) :
    ¬Nonempty (MovingFlag 6 W) := by
  rintro ⟨D⟩
  exact h.no_grass (flag_after_dilation D hw hr (plane_dimension P h.standard.deg1 h.standard.deg2)
    (fun f hf => he (dilate_plane hr P A G f hf)))

end
end StructureCompetition.PencilSelection
