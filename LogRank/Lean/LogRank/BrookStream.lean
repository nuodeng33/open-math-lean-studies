module

public import LogRank.BrookStreamBase

/-! Every member of the generated finite algebra has differentiable evaluations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open scoped Classical

variable {I R : Type} [CommRing R] [Algebra ℝ R] {X : ℝ → I → R}
    {P : Ideal R} {d n : ℕ}

variable [FiniteDimensional ℝ R]

theorem stream_tangent (hx' : ∀ t, ∃ u, Tangent X u t) (a : streamRing X) (t : ℝ) :
    ∃ u, Tangent (fun s => streamEval X s a) u t := by
  change ∃ u, Tangent a.val u t
  refine Algebra.adjoin_induction (s := Set.range (fun i s => X s i))
    (p := fun f _ => ∃ u, Tangent f u t) ?_ ?_ ?_ ?_ a.property
  · rintro _ ⟨i,rfl⟩
    obtain ⟨u,hu⟩ := hx' t
    exact ⟨u i,hu.coord i⟩
  · intro r
    exact ⟨0,Tangent.const (algebraMap ℝ R r)⟩
  · rintro f g _ _ ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,hu.add hv⟩
  · rintro f g _ _ ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,hu.mul hv⟩

theorem stream_continuous (hx' : ∀ t, ∃ u, Tangent X u t)
    (a : streamRing X) (L : R →ₗ[ℝ] ℝ) :
    Continuous (fun s => L (streamEval X s a)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨u,hu⟩ := stream_tangent hx' a t
  exact (hu L).continuousAt

end LogRank.Square.Fast.Brook
