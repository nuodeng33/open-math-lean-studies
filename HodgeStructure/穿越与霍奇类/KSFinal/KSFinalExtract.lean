import KSFinalTrace

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]

variable (F : Family K I A)
variable (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y) = L (y*x))
include hL


variable [Invertible (2 : K)] [FiniteDimensional K A]
    (hn : Fintype.card I % 2 = 0) (hnd : ∀ x : A, (∀ y : A, L (y*x) = 0) → x = 0)

def centralTrace : F.Z →ₗ[K] F.Z →ₗ[K] K :=
  LinearMap.mk₂ K (fun z y => L (y.val*z.val))
    (fun _ _ _ => by rw [Subalgebra.coe_add, mul_add, map_add])
    (fun _ _ _ => by rw [Subalgebra.coe_smul,mul_smul_comm,map_smul])
    (fun _ _ _ => by rw [Subalgebra.coe_add, add_mul, map_add])
    (fun _ _ _ => by rw [Subalgebra.coe_smul,smul_mul_assoc,map_smul])

include hnd hn

theorem centralTrace_bijective : Function.Bijective (F.centralTrace L) := by
  have hi : Function.Injective (F.centralTrace L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact F.central_nondegenerate L hL hn hnd z (fun y => DFunLike.congr_fun hz y)
  have hd : Module.finrank K F.Z = Module.finrank K (F.Z →ₗ[K] K) := by
    rw [Module.finrank_linearMap K K,Module.finrank_self,mul_one]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

variable {J : Type*} [Fintype J] (b : Module.Basis J K F.Z)

omit [Fintype J] in
/-- The only additional test objects needed to extract coefficients of a
    Clifford word are the multiplicity operators in the centralizer itself. -/
theorem dual_tests : ∃ w : J → F.Z, ∀ (x : A) s j,
    L (((F.word s)⁻¹).val * (x * (w j).val)) =
    b.coord j ((F.centralExpansion hn).symm x s) := by
  let e := LinearEquiv.ofBijective _ (F.centralTrace_bijective L hL hn hnd)
  refine ⟨fun j => e.symm (b.coord j),?_⟩
  intro x s j
  rw [F.trace_coefficient L hL hn]
  exact DFunLike.congr_fun (e.apply_symm_apply (b.coord j)) _

/-- Actual reconstruction by cyclic traces. No unknown linear extension of
    a subspace projection occurs in the formula. -/
theorem trace_recovery : ∃ w : J → F.Z, ∀ x : A,
    (∑ s : Finset I, ∑ j : J,
      L (((F.word s)⁻¹).val * (x * (w j).val)) • ((F.word s).val * (b j).val)) = x := by
  obtain ⟨w,hw⟩ := F.dual_tests L hL hn hnd b
  refine ⟨w,fun x => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl ?_) (F.resolve hn x)
  intro s _
  let f := (LinearMap.mulLeft K (F.word s).val).comp F.Z.val.toLinearMap
  have h := congrArg f (b.sum_repr ((F.centralExpansion hn).symm x s))
  rw [map_sum] at h
  simp only [map_smul] at h
  simp only [hw, Module.Basis.coord_apply]
  exact h

omit hL hn hnd [FiniteDimensional K A] in
theorem matrix_recovery {N : Type*} [Fintype N] [DecidableEq N] (hn : Fintype.card I % 2 = 0)
    (G : Family K I (Matrix N N K)) (d : Module.Basis J K G.Z) :
    ∃ w : J → G.Z, ∀ x : Matrix N N K,
      (∑ s : Finset I, ∑ j : J,
        Matrix.trace (((G.word s)⁻¹).val * (x * (w j).val)) •
        ((G.word s).val * (d j).val)) = x := by
  apply G.trace_recovery (Matrix.traceLinearMap N K K) Matrix.trace_mul_comm hn _ d
  intro x hx
  rw [Matrix.ext_iff_trace_mul_left]
  intro y
  rw [mul_zero,Matrix.trace_zero]
  exact hx y

end Family
end
end KSFinal
