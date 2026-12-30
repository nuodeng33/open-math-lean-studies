import ProfilesIntrinsic
import Mathlib.Data.Fintype.EquivFin

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

variable [Nonempty I] [Nonempty U] {j : ℕ}

omit [TopologicalSpace U] [Fintype I] [Nonempty I] in
theorem simultaneous (h : ∀ f : Fin j → U, ∃ i : I, ∀ x, i ∉ S (f x)) :
    ¬ served S j := by
  rintro ⟨T,w,e⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥T) ≤ Fintype.card (Fin j) by simpa using w)
  let f := Function.extend g (fun x : T => x.val) (fun _ => Classical.arbitrary U)
  obtain ⟨i,p⟩ := h f
  obtain ⟨u,hu,r⟩ := e i
  have t := p (g ⟨u,hu⟩)
  rw [show f (g ⟨u,hu⟩) = u from g.injective.extend_apply _ _ _] at t
  exact t r

omit [TopologicalSpace U] [Nonempty I] [Nonempty U] in
theorem flexible (h : ∀ i, ∃ u, i ∈ S u) : served S (Fintype.card I) := by
  choose b g using h
  refine ⟨Finset.univ.image b,?_,fun i => ⟨b i,Finset.mem_image_of_mem b (Finset.mem_univ i),g i⟩⟩
  simpa using Finset.card_image_le (s:=Finset.univ) (f:=b)

end Profiles
