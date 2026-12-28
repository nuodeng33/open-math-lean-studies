module

public import PairCReal.Render

/-! PAIR-CHARTS. All finite and infinite solutions in the independent coordinates lift to the actual paired closure. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

variable {α : Type*} [TopologicalSpace α] {t : α → ℝ} {z : α → Base}

lemma cont_core (hp : Continuous z) (ht : Continuous t) :
    ContRows (fun i => core (z i) (t i)) :=
  ((cont_T hp).pow 2).add ((cont_C ht).mul ((cont_T hp).mul (cont_H hp)))

lemma cont_rows : Continuous (fun y : Data => rows y.2.1 y.2.2) := by
  unfold rows
  apply Continuous.prodMk _ continuous_snd.snd
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma cont_primary (v : Auxiliary) : ContRows (fun y => primary y v) := by
  simp only [primary,completed,add_assoc]
  exact (cont_core continuous_fst ((continuous_apply 0).comp continuous_snd.fst)).add
    (cont_write continuous_fst cont_rows continuous_const)

lemma cont_output (v : Auxiliary) (g : ℝ[X]) : Continuous (fun y => output y v g) :=
  ((cont_primary v).vec 24).prodMk (((cont_H continuous_fst).add (cont_fixed g)).vec 8)

theorem rendered_limit (hy : criterion y) (v : Auxiliary) (hg : g ∈ E) :
    output y v g ∈ closure (joint 24 8 Pair12) := by
  have hs : (fun y => output y v g) '' regular ⊆ joint 24 8 Pair12 := by
    rintro _ ⟨z,hz,rfl⟩
    exact output_mem hz v hg
  exact closure_mono hs (image_closure_subset_closure_image (cont_output v g)
    (mem_image_of_mem _ ((criterion_iff y).mpr hy)))

theorem Fits.sufficient (h : Fits y P D) (hy : criterion y) :
    (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) := by
  obtain ⟨v,he⟩ := aux_exists h.1
  have hh := rendered_limit hy v h.2
  rwa [output,primary,he,add_sub_cancel,add_sub_cancel] at hh

end
end MultiplicationBudget.PairCReal
