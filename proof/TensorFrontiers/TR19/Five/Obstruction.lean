module

public import TensorFrontiers.TR19.Five.Field
public import TensorFrontiers.TR19.Borsuk

/-! A four-parameter family of alternating matrices has a member with vanishing principal Pfaffians. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five


theorem field_obstruction (L : U →ₗ[ℝ] M) :
    ∃ x, x ≠ 0 ∧ kernel (L x) = 0 := by
  by_contra! h
  obtain ⟨e,he,hpole⟩ := pole (L := L) h
  obtain ⟨d,hd⟩ := basis_at (finrank_vec 5) 0 he
  let r := d (Fin.succ 0)
  have hr : ‖r‖ = 1 := d.orthonormal.1 _
  have ho : ⟪r,e⟫ = 0 := hd ▸ d.orthonormal.2 (Fin.succ_ne_zero 0)
  let f (x : U) (i : Fin 3) := ⟪field e r (L x),d i.succ.succ⟫
  have cf : Continuous f :=
    continuous_pi fun _ => ((field_continuous e r).comp
      L.continuous_of_finiteDimensional).inner continuous_const
  have hf (x : U) : f (-x) = -f x := by
    funext i
    simp [f,field_neg]
  obtain ⟨x,hn,hx⟩ := Borsuk.four_three f cf hf
  have hall (i : Fin 5) : ⟪field e r (L x),d i⟫ = 0 := by
    induction i using Fin.cases with
    | zero => rw [hd]; exact field_first _ he r
    | succ i =>
      induction i using Fin.cases with
      | zero => exact field_second _ e r
      | succ j => exact congrFun hx j
  have ht := d.sum_sq_inner_left (field e r (L x))
  simp only [hall, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] at ht
  exact (sq_pos_of_pos (norm_pos_iff.mpr (field_ne _ (h x hn) e r he hr ho (hpole x hn)))).ne ht

end TensorFrontiers.TR19.Five
