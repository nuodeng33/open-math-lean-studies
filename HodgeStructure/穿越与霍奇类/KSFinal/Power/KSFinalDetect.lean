import KSFinalOmega

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [AddCommGroup X] [Module K X]

theorem filter_on_mask (T H : Module.End K X) (hh : H*H=H) (ht : H*(T*H)=T*H) (l : List K) :
    filterRun (T*H) l * H = filterRun T l * H := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h := (filter_mask ⊤ T H hh ht (by simp) (by simp) l).2
    change (T*H-a • 1) * filterRun (T*H) l * H = (T-a • 1) * filterRun T l * H
    rw [mul_assoc,mul_assoc (T-a • 1),ih,sub_mul,sub_mul,
      mul_assoc T H,h]

theorem signal_separated_above [CharZero K] (m d d' : ℕ) (hm : 4 < m) (hd : d' ≤ d) :
    signal K d m ∉ signSpectrum K d' := by
  intro h
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  have hle := List.mem_range.mp hj
  have he' : (↑(4*j+4) : K) = ↑(m+2*d+2*d') := by
    push_cast
    unfold signal signLevel at he
    calc
      _ = (4*(j:K) - 2*(d':K)) + 4 + 2*(d':K) := by ring
      _ = _ := by rw [he]; ring
  have hh := Nat.cast_injective (R := K) he'
  omega

theorem signal_injective [CharZero K] {m d d' : ℕ}
    (h : signal K d m = signal K d' m) : d = d' := by
  unfold signal at h
  exact Nat.cast_injective (R := K)
    (mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num) (add_left_cancel (sub_left_inj.mp h)))

theorem detect_level (T P : Module.End K X) (x : X) (hx : x ≠ 0) (a b : K) (l : List K)
    (hP : ∀ t, T (P t) = a • P t) (hT : T x = b • x)
    (he : filterRun T l = filterValue a l • P) (hb : b ∉ l) : a=b := by
  have h := DFunLike.congr_fun he x
  rw [filter_eigen _ _ _ _ hT,LinearMap.smul_apply] at h
  have h' := congrArg T h.symm
  rw [map_smul,map_smul,hP,hT,smul_comm _ a,smul_comm _ b,← h] at h'
  exact smul_left_injective K (smul_ne_zero (filter_ne b l hb) hx) h'

end
end KSFinal
