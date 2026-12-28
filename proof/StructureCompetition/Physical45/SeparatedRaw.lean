module

public import StructureCompetition.Physical45.BoundedBox

/-! The separated factors themselves use the same bound, including when zero are requested. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

open Transition45

def UniformInputs (p : ℝ[X]) (m : ℕ) (d A : ℝ) :=
  ∃ S : Set ℝ[X], S.Finite ∧ S.ncard = m ∧
    (∀ g ∈ S, ∃ f, LastProduct p f g ∧ Seven A p f g) ∧
    ∀ g ∈ S, ∀ h ∈ S, g ≠ h → d < dist (factor g) (factor h)

variable {p : ℝ[X]} {m : ℕ} {d A B : ℝ}

theorem UniformInputs.distinct (h : UniformInputs p m d A) : DistinctInputs p m d := by
  obtain ⟨S,fin,card,each,sep⟩ := h
  refine ⟨S,fin,card,fun g hg => ?_,sep⟩
  obtain ⟨f,hf,_⟩ := each g hg
  exact ⟨f,hf⟩

theorem UniformInputs.mono (h : UniformInputs p m d A) (le : A ≤ B) :
    UniformInputs p m d B := by
  obtain ⟨S,fin,card,each,sep⟩ := h
  refine ⟨S,fin,card,fun g hg => ?_,sep⟩
  obtain ⟨f,hf,hb⟩ := each g hg
  exact ⟨f,hf,hb.mono le⟩

theorem separated (y : Center) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > (0:ℝ), ∀ (K : Set Normal) (P : Ambient) (r A : ℝ) (m : ℕ), y.Good P r B →
      y.Realized chart K m δ P r → RealWeights y K A P r → UniformInputs (y.raw P r) m d A := by
  obtain ⟨L,hL,estimate⟩ := y.uniform_shift B
  have pos := div_pos hδ hL
  refine ⟨_,pos,fun K P r A m hg real weights => ?_⟩
  let U := y.actualRoots chart K P r
  let g := fun x => y.lowerActual P r (chart x)
  have gap (x : Normal) (hx : x ∈ U) (z : Normal) (hz : z ∈ U) (ne : x ≠ z) :
      δ/L < dist (factor (g x)) (factor (g z)) := by
    apply (div_lt_iff₀' hL).mpr
    refine lt_of_lt_of_le ?_ (estimate _ hg.shift_le _ _
      (y.lower_head (y.scale P r) (chart x)).cap (y.lower_head (y.scale P r) (chart z)).cap)
    rw [← y.observed,← y.observed]
    exact real.atlas.separated x hx z hz ne
  have inj : InjOn g U := by
    intro x hx z hz eq
    by_contra ne
    exact pos.not_ge (by simpa only [eq,dist_self] using (gap x hx z hz ne).le)
  refine ⟨g '' U,real.finite.image g,inj.ncard_image.trans real.count,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(weights x hx).2,(weights x hx).1⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ ne
  exact gap x hx z hz (fun he => ne (congrArg g he))

end
end StructureCompetition.Physical45.Weights
