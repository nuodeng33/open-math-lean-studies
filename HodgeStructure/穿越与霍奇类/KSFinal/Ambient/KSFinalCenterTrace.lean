import KSFinalReverse

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable (F : Family K I A) (J : Adjoint K A) (hf : ∀ i, J.ρ (F.E i) = F.E i)


variable [DecidableEq I] [Fintype I] [Invertible (2:K)]

def putWord (s : Finset I) : F.Z →ₗ[K] A :=
  (LinearMap.mulLeft K (F.word s).val).comp F.Z.val.toLinearMap

def takeWord (hn : Fintype.card I % 2 = 0) (s : Finset I) : A →ₗ[K] F.Z :=
  (LinearMap.proj s).comp (F.centralExpansion hn).symm.toLinearMap

theorem word_retract (hn : Fintype.card I % 2 = 0) (s : Finset I) (z : F.Z) :
    F.takeWord hn s (F.putWord s z) = z := by
  have h : F.putWord s z = F.centralExpansion hn (Pi.single s z) :=
    (F.synthesize_single s z).symm
  rw [h]
  change (F.centralExpansion hn).symm (F.centralExpansion hn _) s = _
  rw [LinearEquiv.symm_apply_apply,Pi.single_eq_same]

theorem put_resolve (hn : Fintype.card I % 2 = 0) (T : Module.End K A) :
    T = ∑ s, (T.comp (F.putWord s)).comp (F.takeWord hn s) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  change T x = ∑ s, T ((F.word s).val * ((F.centralExpansion hn).symm x s).val)
  rw [← map_sum,F.resolve]

include hf

theorem adj_word_retract (hn : Fintype.card I % 2 = 0) (s : Finset I) :
    (F.takeWord hn s).comp (J.ρ.comp (F.putWord s)) =
      revSign K s.card • (F.centerAdj J hf).ρ := by
  apply LinearMap.ext
  intro z
  change F.takeWord hn s (J.ρ ((F.word s).val * z.val)) = _
  rw [F.center_adj_word J hf, map_smul]
  exact congrArg (revSign K s.card • ·) (F.word_retract hn s ((F.centerAdj J hf).ρ z))

theorem full_trace [FiniteDimensional K A] (hn : Fintype.card I % 2 = 0) :
    LinearMap.trace K _ J.ρ =
      (∑ s : Finset I, revSign K s.card) * LinearMap.trace K _ (F.centerAdj J hf).ρ := by
  conv_lhs => rw [F.put_resolve hn J.ρ,map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [LinearMap.trace_comp_comm',F.adj_word_retract J hf hn,map_smul,smul_eq_mul]

end Family
end
end KSFinal
