import KSFinalAjWeights

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

variable {r : ℕ} {F : ℕ→ℕ→Prop}

theorem Classified.hidden (c : Classified r F) (x y : ℕ) :
    Pareto F x y ∧ invisible F x y ↔ 0<x ∧ x+1<r ∧ y=total r x := by
  rw [c.frontier]
  constructor
  · rintro ⟨⟨hx,hn,rfl⟩,hi⟩
    have h0 : x≠0 := by
      rintro rfl
      exact hi 0 1 (by norm_num) (by norm_num) (by norm_num) c.first
    have hr : x≠r := by
      rintro rfl
      exact hi 1 0 (by norm_num) (by norm_num) (by norm_num) c.last
    exact ⟨by omega,by omega,rfl⟩
  rintro ⟨hx,hr,rfl⟩
  exact ⟨⟨by omega,by omega,rfl⟩,c.hide hx (by omega)⟩

theorem Classified.quota (c : Classified r F) {i : ℕ} (hi : i≤r) :
    IsGreatest {v | ∃ u,i≤u ∧ F u v} (total r i) := by
  refine ⟨⟨i,le_rfl,c.witness i hi⟩,?_⟩
  rintro v ⟨u,hu,hv⟩
  obtain ⟨j,hj,hk,hh⟩ := c.upper _ _ hv
  exact hh.trans (antitone (hu.trans hk) hj)

theorem Classified.forced (c : Classified r F) {i u : ℕ} (hi : i+1<r)
    (hu : i≤u) (h : F u (total r i)) : u=i := by
  have hp : Pareto F i (total r i) := (c.frontier _ _).mpr ⟨by omega,by omega,rfl⟩
  exact (hp.2 _ _ h hu le_rfl).1.symm

end ArtinJets
end
end KSFinal
