import KSFinalAxisSigns

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable (F : Family K I A) (J : Adjoint K A) (hf : ∀ i, J.ρ (F.E i) = F.E i)


variable [DecidableEq I] [Fintype I] [Invertible (2:K)] [CharZero K]
    (hz : ∀ z ∈ F.Z, J.ρ z = z → ∃ c : K, c • (1:A) = z)
include hf hz

omit [CharZero K] [Invertible (2:K)] in
theorem axis_scalar (j : I) (x : A) (h : J.ρ x = x)
    (hx : F.signs (Finset.univ.erase j) x) :
    ∃ c : K, c • F.E j = x := by
  have hcomm : F.E j * x = x * F.E j := (F.τ_fixed _ _).mp (by simpa using hx j)
  have hfix : J.ρ (F.E j * x) = F.E j * x := by rw [J.reverse,hf,h,hcomm]
  have hz' : F.E j * x ∈ F.Z := by
    rw [F.mem_Z]
    intro i
    rw [F.τ_mul,F.axis_sign j i,hx i]
    split <;> simp
  obtain ⟨c,hc⟩ := hz _ hz' hfix
  refine ⟨c*(F.ν j)⁻¹,?_⟩
  apply (F.isUnit j).mul_left_cancel
  rw [mul_smul_comm,F.sq,smul_smul,mul_assoc,inv_mul_cancel₀ (F.nz j),mul_one,hc]

omit [CharZero K] in
theorem missing_one (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y)=L (y*x)) (hn : L 1 ≠ 0)
    (s : Finset I) (x : A) (h : J.ρ x = x) (hx : F.signs s x)
    (hs : s.card+1 = Fintype.card I) : F.proj L x = x := by
  have hi : (sᶜ : Finset I).card = 1 := by rw [Finset.card_compl];omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hi
  have he : s = Finset.univ.erase j := by
    ext i
    have hh := Finset.ext_iff.mp hj i
    simp only [Finset.mem_compl,Finset.mem_singleton] at hh
    simp [← hh]
  rw [he] at hx
  obtain ⟨c,rfl⟩ := F.axis_scalar J hf hz j x h hx
  rw [map_smul,F.proj_letter L hL hn]

omit [Invertible (2:K)] in
theorem nine_odd (hd : Fintype.card I = 9) (s : Finset I)
    (x : A) (hx : F.signs s x) (hs : s.card % 2 = 1) : x = 0 := by
  have hc : (F.word Finset.univ).val ∈ F.Z := by
    rw [F.mem_Z]
    intro i
    rw [F.word_sign]
    simp [label,hd]
  have he : J.ρ (F.word Finset.univ).val = (F.word Finset.univ).val := by
    rw [F.reverse_word J hf,Finset.card_univ,hd]
    norm_num [revSign]
  obtain ⟨c,hc'⟩ := hz _ hc he
  have hm := F.move_full s x hx
  have hodd : Odd s.card := Nat.odd_iff.mpr hs
  rw [hodd.neg_one_pow,neg_one_smul] at hm
  have hcomm := Algebra.commutes c x
  rw [Algebra.algebraMap_eq_smul_one,hc'] at hcomm
  rw [hcomm] at hm
  have h2 : (2:K) • (x*(F.word Finset.univ).val) = 0 := by
    rw [two_smul]
    exact (congrArg (·+(x*(F.word Finset.univ).val)) hm).trans (neg_add_cancel _)
  apply (F.word Finset.univ).isUnit.mul_right_cancel
  rw [zero_mul]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end Family
end
end KSFinal
