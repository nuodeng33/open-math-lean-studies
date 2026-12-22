module

public import StructureCompetition.MomentComparison.Moments

/-! A trace cutoff gives a compact set of actual finite decompositions. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem atom_continuous : Continuous (atom (E := E)) := by
  have ho : Continuous (outer (E := E)) := by
    exact (show Continuous (InnerProductSpace.rankOne ℝ : E →L[ℝ] E →L[ℝ] Op E) from
      ContinuousLinearMap.continuous _).clm_apply continuous_id
  exact ho.subtype_mk _

namespace Cone

variable (K : Cone E)

def packets (R : ℝ) : Set (Sym E) :=
  ⋃ m : Fin (finrank ℝ (Sym E)+1), (fun u : Fin m.val → E => ∑ i, atom (u i)) ''
    {u | ∀ i, u i ∈ closedBall 0 (Real.sqrt R) ∩ K.carrier}

lemma packets_compact (R : ℝ) : IsCompact (K.packets R) := by
  apply isCompact_iUnion
  intro m
  refine IsCompact.image (isCompact_pi_infinite fun i => ?_) ?_
  · exact (isCompact_closedBall _ _).inter_right K.closed
  · exact continuous_finsetSum _ fun i _ => atom_continuous.comp (continuous_apply i)

lemma packets_subset (R : ℝ) : K.packets R ⊆ K.moments := by
  intro Z hz
  obtain ⟨m,u,hu,rfl⟩ := Set.mem_iUnion.mp hz
  exact Conic.sum _ fun i _ => K.atom_mem (hu i).2

lemma trace_cutoff {Z : Sym E} {R : ℝ} (hz : Z ∈ K.moments) (h : tr Z ≤ R) :
    Z ∈ K.packets R := by
  obtain ⟨m,u,hm,hu,rfl⟩ := K.finite_moments hz
  simp only [map_sum,tr_atom] at h
  refine Set.mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_of_le hm⟩,u,fun i => ⟨?_,hu i⟩,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun j => ‖u j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h)

theorem moments_closed : IsClosed K.moments := by
  suffices h : closure K.moments ⊆ K.moments from
    closure_eq_iff_isClosed.mp (Set.Subset.antisymm h subset_closure)
  intro Z hz
  let R := tr Z + 1
  have ho : IsOpen {W : Sym E | tr W < R} :=
    isOpen_lt (tr (E := E)).continuous_of_finiteDimensional continuous_const
  have h := ho.inter_closure (t := K.moments) (a := Z) ⟨show tr Z < R from lt_add_one (tr Z),hz⟩
  apply K.packets_subset R
  have hs : {W : Sym E | tr W < R} ∩ K.moments ⊆ K.packets R :=
    fun _ hw => K.trace_cutoff hw.2 (le_of_lt hw.1)
  exact closure_minimal hs (K.packets_compact R).isClosed h

theorem trace_compact (R : ℝ) : IsCompact {Z ∈ K.moments | tr Z ≤ R} :=
  (K.packets_compact R).of_isClosed_subset
    (show IsClosed (K.moments ∩ {Z | tr Z ≤ R}) from K.moments_closed.inter (isClosed_le (tr (E := E)).continuous_of_finiteDimensional continuous_const))
    (fun _ hz => K.trace_cutoff hz.1 hz.2)

end Cone

end

end StructureCompetition.MomentComparison
