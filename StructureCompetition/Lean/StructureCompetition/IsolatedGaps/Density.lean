module

public import StructureCompetition.IsolatedGaps.OpenChart

/-! Exact full-degree coverage and density for the three affine output sets. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set Topology Filter MeasureTheory
open scoped Polynomial
noncomputable section

variable {l : Level} {c : ℝ}

lemma leading_ae (d : ℕ) :
    ∀ᵐ x ∂(volume : Measure (VectorAt d)), (make x).coeff d ≠ 0 := by
  have ht : (make (fun _ : Fin (d+1) => (1:ℝ))).coeff d = 1 :=
    make_get _ ⟨d,by omega⟩
  exact polynomial_ae_ne volume (make_rows d) (ht.trans_ne one_ne_zero)

theorem total_dense (l : Level) (c : ℝ) :
    Dense (total l c) ↔ 1/2 ≤ |displacement l c| := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨x,hx⟩ := miss_survives hc
    exact hx (h x)
  intro hc
  exact Measure.dense_of_ae ((leading_ae l.degree).mono fun _ hx => Or.inl (exact_all hc hx))

theorem total_gap (l : Level) (c : ℝ) :
    (∃ x : VectorAt l.degree, ∃ ε : ℝ, 0 < ε ∧
      Metric.ball x ε ⊆ (closure (total l c))ᶜ) ↔ |displacement l c| < 1/2 := by
  constructor
  · rintro ⟨x,ε,hε,h⟩
    by_contra! he
    exact h (Metric.mem_ball_self hε) ((total_dense l c).mpr he x)
  intro h
  obtain ⟨x,hx⟩ := miss_survives h
  exact ⟨x,Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx⟩

theorem single_level (j l : Level) :
    ¬Dense (total l j.budget) ↔ l = j := by
  rw [total_dense,not_le,← joint_gap,isolate]

theorem other_exact (j l : Level) (hj : l ≠ j) (x : VectorAt l.degree)
    (ht : (make x).coeff l.degree ≠ 0) : x ∈ total l j.budget := by
  have hd : Dense (total l j.budget) :=
    Classical.byContradiction (fun hh => hj ((single_level j l).mp hh))
  exact Or.inl (exact_all ((total_dense ..).mp hd) ht)

end

end StructureCompetition.IsolatedGaps
