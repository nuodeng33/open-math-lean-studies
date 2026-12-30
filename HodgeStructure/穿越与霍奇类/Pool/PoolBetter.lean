import PoolGain

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Elementwise
variable {f : Matrix ι ι ℝ →ₗ[ℝ] ℝ}

theorem better [Nontrivial ι] {S : Matrix ι ι ℝ} (hp : S.PosSemidef) (hd : 1 ≤ S.det)
    (hn : f ≠ 0) (hf : ∀ X, f Xᵀ = f X) :
    ∃ m : ι → ℤ, m ≠ 0 ∧ f (toR (outer m)) < f S := by
  by_contra! he
  have ht := positive_test hf he
  obtain ⟨B,hb⟩ := root_matrix ht
  have hne : Bᵀ ≠ 0 := by
    intro hz
    apply hn
    apply LinearMap.ext
    intro X
    rw [represents,hb,hz,mul_zero,zero_mul,Matrix.trace_zero]
    rfl
  obtain ⟨m,hm,h⟩ := gain hne hp hd
  apply (he m hm).not_gt
  rw [on_single,represents,hb]
  rw [TiltChoice.cost,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  rw [trace_mul_cycle,transpose_transpose] at h
  exact h

def saturation (ι : Type*) : Set (Matrix ι ι ℝ) :=
   {Y | ∃ m : ι → ℤ, m ≠ 0 ∧ Y + Yᵀ = toR (outer m) + toR (outer m)}

omit [Fintype ι] [DecidableEq ι] in
theorem included {m : ι → ℤ} (hm : m ≠ 0) : toR (outer m) ∈ saturation ι :=
  ⟨m,hm, by rw [(outer_symm m).eq]⟩

theorem all_prices [Nontrivial ι] {S : Matrix ι ι ℝ} (hp : S.PosSemidef) (hd : 1 ≤ S.det)
    (hn : f ≠ 0) : ∃ X ∈ saturation ι, f X < f S := by
  by_cases h : ∀ X, f Xᵀ = f X
  · obtain ⟨m,hm,he⟩ := better hp hd hn h
    exact ⟨_, included hm,he⟩
  push Not at h
  obtain ⟨X,hx⟩ := h
  let m : ι → ℤ := fun _ => 1
  have hm : m ≠ 0 := by
    intro he
    have hh : (1 : ℤ) = 0 := congrFun he (Classical.arbitrary ι)
    exact one_ne_zero hh
  let c := (f S - f (toR (outer m)) - 1) / (f Xᵀ - f X)
  refine ⟨toR (outer m) + c • (Xᵀ - X),⟨m,hm,?_⟩,?_⟩
  · rw [transpose_add,transpose_smul,transpose_sub,transpose_transpose,(outer_symm m).eq]
    simp only [smul_sub]
    abel
  · rw [map_add,map_smul,map_sub,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    linarith

end
end TestCost
