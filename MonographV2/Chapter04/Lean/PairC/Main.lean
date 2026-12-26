module

public import PairC.PositiveEscape
public import PairC.Escape

/-! PAIR-CHARTS. Full criterion in all independent coordinates, without any size bounds on the inputs to the final product. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

variable {p : Base} {K N : Six} {x : Four} {a : Aux} {j b r s t : ℝ} {y : Data}

theorem positive_iff (y : Data) :
    (y,(0:ℝ)) ∈ closure tailGraph ↔ atInfinity y := by
  refine ⟨?_,atInfinity.positive⟩
  intro h
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h
  change ∀ n, ∃ b : ℝ, 0 < b ∧ (z n).2 = b⁻¹ ∧ (z n).1.1 4 ≠ 0 ∧ Cross (z n).1 b ∧
    ∃ x, q (z n).1.1 x = trial (z n).1.1 (z n).1.2.1 (z n).1.2.2 b at hz
  choose b pos he _ hc hx using hz
  choose x hs using hx
  have hu : Tendsto (fun i => (z i).1) atTop (𝓝 y) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hv : Tendsto (fun i => (z i).2) atTop (𝓝 0) :=
    continuous_snd.continuousAt.tendsto.comp ht
  have hb : Escapes b := ⟨hv.congr' (Eventually.of_forall he),
    Eventually.of_forall fun i => (pos i).ne'⟩
  exact infinite_cross hu hb (X := x) (fun i => ⟨hc i,hs i⟩)

theorem atInfinity.mem (h : atInfinity y) : y ∈ closure regular := by
  have sub : Prod.fst '' tailGraph ⊆ regular := by
    rintro _ ⟨z,⟨b,_,_,hn,hb,hs⟩,rfl⟩
    exact ⟨⟨b,hb,hs⟩,hn⟩
  exact closure_mono sub (image_closure_subset_closure_image continuous_fst
    (mem_image_of_mem _ h.positive))

theorem criterion_iff (y : Data) : y ∈ closure regular ↔ criterion y := by
  refine ⟨fun h => raw_necessary (regular_dense ▸ h),?_⟩
  rintro (⟨b,h⟩|h)
  · rw [regular_dense];exact h.mem
  exact h.mem

theorem criterion_closed : IsClosed {y | criterion y} := by
  have h : {y | criterion y} = closure regular := by
    ext y
    exact (criterion_iff y).symm
  rw [h]
  exact isClosed_closure

end
end MultiplicationBudget.PairC
