import KSFinalCasimir

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

variable {r : ℕ} {Z : Subalgebra K A} {L : A →ₗ[K] K}


namespace Family

variable [Fintype I] [DecidableEq I] [Invertible (2:K)] [FiniteDimensional K A]
    (F : Family K I A) (hl : ∀ x y, L (x*y) = L (y*x))
    (hi : Fintype.card I % 2 = 0) (hnd : ∀ x : A, (∀ y : A, L (y*x)=0) → x=0)

include hl hi hnd

/-- The trace-dual pair exists over the original field, for any even system. -/
theorem hasFrame (hr : Module.finrank K F.Z = r) : Nonempty (TraceFrame F.Z L r) := by
  let b := Module.finBasisOfFinrankEq K F.Z hr
  let e := LinearEquiv.ofBijective _ (F.centralTrace_bijective L hl hi hnd)
  let w := fun i => e.symm (b.coord i)
  have hw (i) (z : F.Z) : L (z.val * (w i).val) = b.repr z i :=
    DFunLike.congr_fun (e.apply_symm_apply (b.coord i)) z
  have hb (i j) : L ((b i).val * (w j).val) = if i=j then 1 else 0 := by
    rw [hw,Module.Basis.repr_self,Finsupp.single_apply]
    by_cases h : i=j <;> simp [h, Ne.symm]
  refine ⟨⟨fun i => (b i).val,fun i => (w i).val,fun i => (b i).property,fun i => (w i).property,
    fun i => (hb i i).trans (ite_eq_left rfl),?_,?_⟩⟩
  · intro z hz
    apply Eq.trans _ (congrArg F.Z.val.toLinearMap (b.sum_repr ⟨z,hz⟩))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hl, hw i ⟨z,hz⟩]
    rfl
  · intro z hz
    have hi' : (∑ i, L ((b i).val * z) • w i) = (⟨z,hz⟩ : F.Z) := by
      apply e.injective
      apply b.ext
      intro j
      rw [map_sum,LinearMap.sum_apply]
      have h (i) : e (w i) (b j) = if j=i then 1 else 0 := hb j i
      simp only [map_smul,LinearMap.smul_apply,h,smul_eq_mul,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_ite_eq (Finset.univ : Finset (Fin r)) _ _, ite_eq_left (Finset.mem_univ _)]
      rfl
    have ht := congrArg F.Z.val.toLinearMap hi'
    rw [map_sum] at ht
    simp only [map_smul] at ht
    exact ht

end Family

end
end KSFinal
