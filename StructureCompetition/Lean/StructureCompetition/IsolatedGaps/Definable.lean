module

public import StructureCompetition.IsolatedGaps.Slices
public import StructureCompetition.SemiGeometry.Relative

/-! Semialgebraicity of the affine image, all added trajectories and the closed Euclidean cone. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set
open scoped Polynomial
noncomputable section

lemma semi_base (l : Level) (c : ℝ) : Semi (fun x => x ∈ baseSet l c) := by
  let E := VectorAt l.degree × Space l
  have he (β : ℝ) : Semi (fun x : E => Related (encode l β x.2) (make x.1)) :=
    semi_related ((encode_rows l β).pull PMap.snd)
      ⟨l.degree,fun x => (encode_head l β x.2).degree.le⟩
      (make_rows.pull PMap.fst) (make_short.pull Prod.fst)
  have hu := ((image_semi l c).preimage (PMap.snd (E := VectorAt l.degree))).and (he 1)
  refine ((he 0).exists_vector.or hu.exists_vector).congr ?_
  intro x
  rw [base_iff,full_slices]

theorem semi_added (l : Level) : Semi (fun x => x ∈ added l) := by
  cases l
  · exact Semi.const False
  · exact Semi.const False
  exact semi_after .six 2 56

theorem semi_total (l : Level) (c : ℝ) : Semi (fun x => x ∈ total l c) :=
  (semi_base l c).or (semi_added l)

theorem semi_closed (l : Level) (c : ℝ) : Semi (fun x => x ∈ (closedModel l c).carrier) :=
  (SemiGeometry.semi_closure (semi_total l c)).preimage
    (PMap.linear (readCoeffs l.degree).toLinearEquiv.toLinearMap)

end

end StructureCompetition.IsolatedGaps
