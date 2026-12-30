import KSFinalDetect

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]

variable (F : Family K I A)
variable (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y) = L (y*x))
include hL


variable [Invertible (2:K)] (h1 : L 1 ≠ 0)
include h1

omit [DecidableEq I] in
theorem proj_range : (F.proj L).range = Submodule.span K (Set.range F.E) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hx
    rw [F.proj_val]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨_,F.proj_letter L hL h1 i⟩

variable {m : ℕ} (hm : L 1 = m)
include hm
omit h1
variable [CharZero K] (hn : 4 < m)
include hn

theorem response_gain (x : A) :
    F.response L (F.proj L x) =
    signal K (Fintype.card I) m • F.proj L x := by
  have hv : L 1 ≠ 0 := by rw [hm]; exact Nat.cast_ne_zero.mpr (by omega)
  rw [response_val, F.proj_idem L hL hv,F.sum_on_proj,hm,smul_smul,← sub_smul,signal]
  congr 1
  ring

theorem response_eigen (i : I) :
    F.response L (F.E i) = signal K (Fintype.card I) m • F.E i := by
  have hv : L 1 ≠ 0 := by rw [hm]; exact Nat.cast_ne_zero.mpr (by omega)
  simpa only [F.proj_letter L hL hv] using F.response_gain L hL hm hn (F.E i)

theorem isolate_axes :
    filterRun (F.response L) (signSpectrum K (Fintype.card I)) =
      filterValue (signal K (Fintype.card I) m) (signSpectrum K (Fintype.card I)) • F.proj L := by
  have hv : L 1 ≠ 0 := by rw [hm]; exact Nat.cast_ne_zero.mpr (by omega)
  exact signal_formula F.τ F.τ_involution F.τ_commute _ _ m (F.proj_idem L hL hv)
    (F.proj_commute L hL) (fun x => by rw [response_val,hm]) (F.sum_on_proj L)

theorem no_larger_level (d : ℕ) (hd : Fintype.card I ≤ d) (x : A)
    (hx : x ≠ 0) (he : F.response L x = signal K d m • x) : Fintype.card I = d :=
  signal_injective (detect_level (F.response L) (F.proj L) x hx _ _ _
    (F.response_gain L hL hm hn) he (F.isolate_axes L hL hm hn)
    (signal_separated_above m d _ hn hd))

variable (J : Adjoint K A) (hf : ∀ i, J.ρ (F.E i) = F.E i)
    (hJ : ∀ x, L (J.ρ x) = L x)
include hf hJ

theorem read_axes :
    filterRun (F.response L * J.mask) (signSpectrum K (Fintype.card I)) * J.mask =
      filterValue (signal K (Fintype.card I) m) (signSpectrum K (Fintype.card I)) • F.proj L := by
  rw [filter_on_mask _ _ J.mask_idem (F.response_mask L J hf),
      F.isolate_axes L hL hm hn,smul_mul_assoc,F.proj_mask J hf L hL hJ]

end Family
end
end KSFinal
