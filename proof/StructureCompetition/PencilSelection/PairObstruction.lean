module

public import StructureCompetition.PencilSelection.OldColumn

/-!
# A two-output obstruction for every independent pair in the plane

PAIR-OBSTRUCTION.md §§1–4. Assume a standard weak pair, the four
nonzero row tests and failure of the whole readout-space limit.
Then every independent pair modulo the prefix has positive
simultaneous distance. Only the two actual readouts are capped.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open SharedReadout

variable {P : Prefix} {F G x y f g : ℝ[X]}

theorem old_minor (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hx : x ∈ P.V) (hy : y ∈ P.V) :
    mixedMinor (F+x) (G+y) = mixedMinor F G := by
  have hr := ratio_shift hs hf hg hx hy
  have hu : G+y-G ∈ alignedRows 3 0 := by
    rw [add_sub_cancel_left]
    exact prefix_aligned P hy
  have ha (n : ℕ) (hn : 12 < n) : (F+x).coeff n = F.coeff n := by
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt ((bounded_V P _ hx).trans_lt hn),add_zero]
  have hb (n : ℕ) (hn : 12 < n) : (G+y).coeff n = G.coeff n := by
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt ((bounded_V P _ hy).trans_lt hn),add_zero]
  dsimp only [mixedMinor]
  rw [hr.alpha,hr.beta,readOdd_eq hu,ha 22 (by decide),ha 21 (by decide),
    hb 18 (by decide),hb 17 (by decide),hr.minor]

theorem PairGuards.old (h : PairGuards F G) (hs : StandardPair F G)
    (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) (hx : x ∈ P.V) (hy : y ∈ P.V) :
    PairGuards (F+x) (G+y) := by
  have hr := ratio_shift hs hf hg hx hy
  have hf' := (P.V*P.V).add_mem hf (V_le_V_square P hx)
  have hg' := (P.V*P.V).add_mem hg (V_le_V_square P hy)
  refine ⟨(hr.low 6 (by decide)).trans_ne h.first,(hr.low 7 (by decide)).trans_ne h.second,
    ?_,(old_minor hs hf hg hx hy).trans_ne h.mixed⟩
  rw [weak_chi (hs.old hx hy) hf' hg',← weak_chi hs hf hg]
  exact h.direct

theorem old_plane (hx : x ∈ P.V) (hy : y ∈ P.V) :
    P.plane (F+x) (G+y) = P.plane F G := by
  refine le_antisymm (plane_le P (V_le_plane _ _ _) ?_ ?_)
    (plane_le P (V_le_plane _ _ _) ?_ ?_)
  · exact (P.plane F G).add_mem (plane_left _ _ _) (V_le_plane _ _ _ hx)
  · exact (P.plane F G).add_mem (plane_right _ _ _) (V_le_plane _ _ _ hy)
  · simpa using (P.plane (F+x) (G+y)).sub_mem (plane_left _ _ _) (V_le_plane _ _ _ hx)
  simpa using (P.plane (F+x) (G+y)).sub_mem (plane_right _ _ _) (V_le_plane _ _ _ hy)

theorem pair_obstruction (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (h : PairGuards F G) (hw : image (P.plane F G) ∉ grass (programs 6))
    (hx : f ∈ P.plane F G) (hy : g ∈ P.plane F G) (hi : IndependentMod P.V f g) :
    0 < rho24 f g := by
  refine positive_pair_of_centered hs hf ?_ hx hy hi
  intro v hv w hu hc
  have ht := (h.old hs hf hg hv hu).closure (hs.old hv hu)
    ((P.V*P.V).add_mem hf (V_le_V_square P hv)) ((P.V*P.V).add_mem hg (V_le_V_square P hu)) hc
  rw [old_plane hv hu] at ht
  exact hw ht

end
end StructureCompetition.PencilSelection
