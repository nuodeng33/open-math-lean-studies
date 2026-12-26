module

public import CutRanks.Tangent

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds

variable {K : Type} [Field K] [CharZero K] {V : Space K} {p : K[X]}
  {d : Diff K} {s : Finset K} {S : IntermediateField ℚ K} {D : Finset ℕ}

lemma fixed (h : ∀ x ∈ s, d x = 0) {x : K} (hx : x ∈ generated s) : d x = 0 := by
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap c => exact d.map_algebraMap c
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | mul _ _ _ _ ha hb => rw [d.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  | inv _ _ ha => rw [d.leibniz_inv,ha,smul_zero]

def relative (d : Diff K) (h : ∀ x ∈ S, d x = 0) : K →ₗ[S] K where
  toFun := d
  map_add' := map_add d
  map_smul' c x := by
    change d (c.val * x) = c.val * d x
    rw [d.leibniz,h _ c.property,smul_zero,add_zero,smul_eq_mul]

lemma belongs (df : Defined S V) (piv : Pivots V D)
    (test : ∀ f : Module.Dual S K, act f p ∈ V) : p ∈ V := by
  by_contra outside
  obtain ⟨v,hv,missing,_,_⟩ := piv.reduce outside
  have nz : p-v ≠ 0 := fun he => outside ((sub_eq_zero.mp he).symm ▸ hv)
  have ne : (p-v).leadingCoeff ∉ (⊥ : Submodule S K) :=
    fun h => leadingCoeff_ne_zero.mpr nz (by simpa using h)
  obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ne inferInstance
  have hv' : act f (p-v) ∈ V := by
    have eq : act f (p-v) = act f p - act f v := by
      ext j
      simp only [coeff_act,coeff_sub,map_sub]
      rfl
    rw [eq]
    exact V.sub_mem (test f) (df S le_rfl f _ hv)
  have high : (act f (p-v)).coeff (p-v).natDegree ≠ 0 := by
    rw [coeff_act,coeff_natDegree]
    intro h
    exact hf (Subtype.ext h)
  have eq := le_antisymm (degree_act f (p := p-v) le_rfl) (le_natDegree_of_ne_zero high)
  exact missing (eq ▸ piv.mem hv' (fun h => high (by rw [h,coeff_zero])))

theorem fixed_prefix (df : Defined (generated s) V) (piv : Pivots V D)
    (h : ∀ x ∈ s, d x = 0) (hp : p ∈ V) : vary d p ∈ V := by
  apply belongs df piv
  intro f
  let T := relative d (S := generated s) (fun _ hx => fixed h hx)
  have eq : act f (vary d p) = act (f.comp T) p := by
    ext j
    rw [coeff_act,coeff_vary,coeff_act]
    rfl
  rw [eq]
  exact df _ le_rfl (f.comp T) _ hp

end
end MultiplicationBudget.CutRanks
