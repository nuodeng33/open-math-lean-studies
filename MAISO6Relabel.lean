module

public import MAISO6Law

@[expose] public section

/-! Put the witness on the actual width index Fin H. No change to the
network or to the loss; all physical coordinates are present. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory
variable {p H : ℕ} {I J : Type} [Fintype I] [Fintype J]

def relabel (e : I ≃ J) : Params J p →L[ℝ] Params I p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w ∘ e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem relabel_output (e : I ≃ J) (w : Params J p) : output (relabel e w) = output w := by
  funext a b c
  exact e.sum_comp (fun j => contribution w j a b c)

theorem relabel_norm (e : I ≃ J) (w : Params J p) : normSq (relabel e w) = normSq w :=
  e.sum_comp (fun j => ∑ a, ((w j).1 a ^ 2 + (w j).2.1 a ^ 2 + (w j).2.2 a ^ 2))

omit [Fintype I] in
theorem relabel_noncan (e : I ≃ J) (w : Params J p) (h : noncancelling w) :
    noncancelling (relabel e w) := by
  intro L hL
  obtain ⟨a,b,c,hc⟩ := h (L.map e.toEmbedding) hL.map
  rw [Finset.sum_map] at hc
  exact ⟨a,b,c,hc⟩

theorem relabel_sub (e : I ≃ J) (w : Params J p)
    (h : Function.Surjective (fderiv ℝ output w)) :
    Function.Surjective (fderiv ℝ output (relabel e w)) := by
  have hh : output ∘ (relabel e : Params J p →L[ℝ] Params I p) = output :=
    funext (relabel_output e)
  have hf := fderiv_comp w
    (g:=output) (f:=(relabel e : Params J p →L[ℝ] Params I p))
    (output_smooth.differentiable (by simp) _) ((relabel e).differentiable _)
  rw [hh] at hf
  intro y
  obtain ⟨t,ht⟩ := h y
  rw [hf] at ht
  exact ⟨_,ht⟩

variable [NeZero p]
theorem paper_small_width (hp : 5 ≤ p) (ho : Odd p) (hH : p^2 ≤ H) :
    ∃ w : Params (Fin H) p, output w = target ∧ √(normSq w) < radius p ∧
      (∀ j, active w j ∧ ¬singleFrequency w j) ∧ distinctRays w ∧ noncancelling w ∧
      Function.Surjective (fderiv ℝ output w) := by
  obtain ⟨w,hw,he,hi,hj,hr,hn,hs⟩ := mixed_regular_fit hp ho hH
  let e : Fin H ≃ Slots p (H-p^2) := Fintype.equivOfCardEq ((Fintype.card_fin H).trans hw.symm)
  refine ⟨relabel e w,(relabel_output e w).trans he,by rw [relabel_norm];exact hi,
    fun i => hj (e i),?_,relabel_noncan e w hn,relabel_sub e w hs⟩
  intro i j a ha
  exact e.injective (hr (e i) (e j) a ha)

#print axioms paper_small_width
end
end MAIS.O6
