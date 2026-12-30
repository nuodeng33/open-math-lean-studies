import KSFinalRotations

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


theorem continuous_form (f : QMat →ₗ[ℚ] ℚ) : Continuous f := by
  have h : (fun x : QMat => f x) = fun x => ∑ i, ∑ j, x i j * f (Matrix.single i j 1) := by
    funext x
    have hh : (∑ i, ∑ j, x i j • Matrix.single i j (1:ℚ)) = x := by
      ext a b
      simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul,
        mul_ite,mul_one,mul_zero,ite_and]
      simp
    conv_lhs => rw [← hh]
    simp only [map_sum,map_smul,smul_eq_mul]
  change Continuous (fun x => f x)
  rw [h]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_id.matrix_elem i j).mul continuous_const

/-- All limits here come from actual curves, with a single punctured
    parameter. No choice of a separate parameter for each desired element. -/
def attainable (R : ℚ → Submodule ℚ QMat) : Submodule ℚ QMat where
  carrier := {x | ∃ f : ℚ → QMat, Continuous f ∧ f 0=x ∧ ∀ t, t ≠ 0 → f t∈R t}
  zero_mem' := ⟨fun _ => 0,continuous_const,rfl,fun t _ => (R t).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl,ha⟩ ⟨g,hg,rfl,hb⟩
    exact ⟨fun t => f t+g t,hf.add hg,rfl,fun t h => (R t).add_mem (ha t h) (hb t h)⟩
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl,h⟩
    exact ⟨fun t => a • f t,by fun_prop,rfl,fun t ht => (R t).smul_mem _ (h t ht)⟩

theorem attainable_closed (R : ℚ → Submodule ℚ QMat) (hr : ∀ t, closed (R t)) :
    closed (attainable R) := by
  rintro _ ⟨f,hf,rfl,ha⟩ _ ⟨g,hg,rfl,hb⟩
  exact ⟨fun t => br (f t) (g t),(hf.mul hg).sub (hg.mul hf),rfl,
    fun t h => hr t _ (ha t h) _ (hb t h)⟩

theorem eventual_span (B : Submodule ℚ QMat) (R : ℚ → Submodule ℚ QMat)
    (hR : ∀ t, R t ≤ B) (h : B ≤ attainable R) :
    ∀ᶠ t in 𝓝 (0:ℚ), t ≠ 0 → R t = B := by
  let b := Module.finBasis ℚ B
  let J := Fin (Module.finrank ℚ B)
  have hm (i : J) : ∃ f : ℚ → QMat, Continuous f ∧ f 0 = (b i).val ∧
      ∀ t, t ≠ 0 → f t ∈ R t := h (b i).property
  choose f hf hf0 hfmem using hm
  choose q hq using fun i : J => (b.coord i).exists_extend
  let M : ℚ → Matrix J J ℚ := fun t => Matrix.of fun i j => q i (f j t)
  have hc : Continuous M := by
    apply continuous_matrix
    exact fun i j => (continuous_form (q i)).comp (hf j)
  have h0 : M 0 = 1 := by
    ext i j
    change q i (f j 0) = _
    rw [hf0]
    have hh : q i (b j).val = b.coord i (b j) := DFunLike.congr_fun (hq i) (b j)
    rw [hh,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
      Matrix.one_apply]
  have hn : (M 0).det ≠ 0 := by rw [h0,Matrix.det_one];exact one_ne_zero
  filter_upwards [hc.matrix_det.continuousAt.eventually_ne hn] with t ht hne
  let v : J → R t := fun i => ⟨f i t,hfmem i t hne⟩
  have hi : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (LinearMap.pi (fun i => (q i).comp (R t).subtype))
    exact Matrix.linearIndependent_cols_of_det_ne_zero ht
  have hl := hi.fintype_card_le_finrank
  rw [show Fintype.card J = Module.finrank ℚ B from Fintype.card_fin _] at hl
  exact Submodule.eq_of_le_of_finrank_le (hR t) hl

end Budget
end
end KSFinal
