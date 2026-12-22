module

public import StructureCompetition.SemiGeometry.Separation

/-! At maximal projection dimension, a continuous section is isolated on a smaller patch. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Module
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {k : ℕ} {S : Set E} {U : Set (Model k)} {f : Model k → E}

def coord (i : Fin (finrank ℝ E)) : E →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (coords E).toLinearMap

lemma coord_separation (h : Semi (fun x => x ∈ S)) (hk : dimension S ≤ k)
    (g : E →ₗ[ℝ] Model k) (ho : IsOpen U) (hu : U.Nonempty) (hf : ContinuousOn f U)
    (A : Finset (Fin (finrank ℝ E))) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ d > (0:ℝ), ∀ i ∈ A,
      IsolatedOn ((g.prod (coord i)) '' S) (fun z => coord i (f z)) V d := by
  induction A using Finset.induction generalizing U with
  | empty => exact ⟨U,Subset.rfl,ho,hu,1,one_pos,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨V,hv,hv',hV,d,hd,hi⟩ := ih ho hu hf
    have hs := semi_image h (PMap.linear (g.prod (coord i)))
    have hn : ¬ (interior (g.prod (coord i) '' S)).Nonempty :=
      fun hh => hk.not_gt (increase g (coord i) hh)
    have hc : ContinuousOn (fun z => coord i (f z)) V :=
      (coord i).continuous_of_finiteDimensional.comp_continuousOn (hf.mono hv)
    obtain ⟨W,hw,hw',hW,c,hc',hj⟩ := isolate hs hn hv' hV hc
    refine ⟨W,hw.trans hv,hw',hW,min c d,lt_min hc' hd,?_⟩
    intro j hji z hz t ht hlt
    rcases Finset.mem_insert.mp hji with rfl|h'
    · exact hj _ hz _ ht (lt_min_iff.mp hlt).1
    exact hi _ h' _ (hw hz) _ ht (lt_min_iff.mp hlt).2

theorem section_isolated (h : Semi (fun x => x ∈ S)) (hk : dimension S ≤ k)
    (g : E →ₗ[ℝ] Model k) (ho : IsOpen U) (hu : U.Nonempty) (hf : ContinuousOn f U) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ d > (0:ℝ), ∀ x ∈ S, g x ∈ V →
      gap x (f (g x)) < d → x = f (g x) := by
  obtain ⟨V,hv,hv',hV,d,hd,hi⟩ := coord_separation h hk g ho hu hf Finset.univ
  refine ⟨V,hv,hv',hV,d,hd,?_⟩
  intro x hx hg hh
  apply (coords E).injective
  funext i
  exact hi i (Finset.mem_univ _) (g x) hg (coord i x) ⟨x,hx,rfl⟩ ((dist_pi_lt_iff hd).mp hh i)

end

end StructureCompetition.SemiGeometry
