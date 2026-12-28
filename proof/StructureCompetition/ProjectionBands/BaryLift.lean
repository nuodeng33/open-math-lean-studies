module

public import StructureCompetition.ProjectionBands.BaryLayer

/-! Existence of nested nonnegative coordinates, first in the full cone and
then on the prescribed faces of a complex. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

namespace Bary

theorem lift_point (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ l : Finset V → ℝ, (∀ σ, 0 ≤ l σ) ∧ Nested l ∧
      (∀ σ ∈ support l, σ.Nonempty ∧ σ ⊆ positive x) ∧ realize l = x := by
  induction h : (positive x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases ne : (positive x).Nonempty
    · obtain ⟨a,ha,y,hy,sub,eq⟩ := peel hx ne
      obtain ⟨l,hl,hc,hs,e⟩ := ih _ ((Finset.card_lt_card sub).trans_eq h) y hy rfl
      let m := l + layer (positive x) a
      have labels (σ) (hσ : σ ∈ support m) : σ ∈ support l ∨ σ = positive x := by
        by_cases t : σ = positive x
        · exact Or.inr t
        left
        change 0 < l σ + layer (positive x) a σ at hσ
        change 0 < l σ
        simpa only [layer,ite_eq_right (Ne.symm t),add_zero] using hσ
      have data (σ) (hσ : σ ∈ support m) : σ.Nonempty ∧ σ ⊆ positive x := by
        rcases labels σ hσ with u|rfl
        · exact ⟨(hs σ u).1,(hs σ u).2.trans sub.1⟩
        exact ⟨ne,Finset.Subset.refl _⟩
      refine ⟨m,fun σ => add_nonneg (hl σ) (layer_nonneg _ ha.le _),?_,data,?_⟩
      · intro σ hσ τ hτ
        rcases labels σ hσ with s|rfl
        · rcases labels τ hτ with t|rfl
          · exact hc _ s _ t
          exact Or.inl (data σ hσ).2
        exact Or.inr (data τ hτ).2
      unfold m
      rw [map_add,e,eq]
    have e : x = 0 := by
      funext i
      exact le_antisymm (not_lt.mp fun hi => ne ⟨i,(positive_iff _ _).mpr hi⟩) (hx i)
    refine ⟨0,fun _ => le_rfl,?_,?_,by rw [map_zero,e]⟩
    · intro σ hσ
      exact (lt_irrefl (0:ℝ) hσ).elim
    intro σ hσ
    exact (lt_irrefl (0:ℝ) hσ).elim

theorem onto (K : Set (V → ℝ)) (simplex : ∀ x ∈ K, normalized x) :
    SurjOn realize (carrier K) K := by
  intro x hx
  obtain ⟨hn,hm⟩ := simplex x hx
  obtain ⟨l,hl,hc,hs,e⟩ := lift_point x hn
  have total := mass hl fun σ hσ => (hs σ hσ).1
  rw [e,hm] at total
  refine ⟨l,⟨⟨hl,total.symm⟩,hc,fun σ hσ => ?_⟩,e⟩
  exact ⟨(hs σ hσ).1,x,hx,fun i hi => (positive_iff x i).mp ((hs σ hσ).2 hi)⟩

end Bary

end
end StructureCompetition.ProjectionBands
