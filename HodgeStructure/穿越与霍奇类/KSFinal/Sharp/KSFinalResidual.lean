import KSFinalCompanion

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family

variable [Invertible (2:K)] [DecidableEq I] [Fintype I]
    (F : Family K I A) (J : Adjoint K A) {neg : Bool}

def oddLane (s : Finset I) : Bool := if s.card % 2 = 0 then false else true

omit [Invertible (2:K)] in
theorem signed_tail (s : Finset I) (u : Companion F J (oddLane s) neg) (i : I) :
    F.τ i ((F.word s).val*u.x) =
      if i ∈ s then -((F.word s).val*u.x) else (F.word s).val*u.x := by
  rw [F.τ_mul,F.word_sign,u.axis]
  by_cases he : s.card % 2 = 0 <;> by_cases hi : i ∈ s <;> simp [oddLane,label,he,hi]

variable (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y) = L (y*x))
include hL

omit [DecidableEq I] [Fintype I] in
theorem point_zero (s : Finset I) (u : Companion F J (oddLane s) neg) (i : I) :
    L (F.E i * ((F.word s).val * u.x)) = 0 := by
  let z := u.symmetry
  let y := F.E i * ((F.word s).val * u.x)
  have ha : y*z = -(z*y) := by
    have hr : u.x * u.symmetry = -(u.symmetry * u.x) :=
      neg_eq_iff_eq_neg.mp u.reversed.symm
    change _ * u.symmetry = -(u.symmetry * _)
    unfold y
    rw [mul_assoc,mul_assoc,hr,mul_neg,mul_neg,← mul_assoc (F.word s).val,word,
      F.commute_letters _ u.commutes,mul_assoc u.symmetry,← mul_assoc,u.commutes,mul_assoc]
  obtain ⟨b,hb,hb'⟩ := isUnit_iff_exists.mp u.invertible
  have hz : L y = -L y := by
    calc
      _ = L (y*(u.symmetry*b)) := by rw [hb,mul_one]
      _ = _ := by rw [← mul_assoc,ha,neg_mul,map_neg,mul_assoc,hL u.symmetry,
          mul_assoc,hb',mul_one]
  have hh : (2:K) • L y = 0 := by
    rw [two_smul]
    exact (congrArg (· + L y) hz).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hh).resolve_left (Invertible.ne_zero _)

variable (hf : ∀ i, J.ρ (F.E i) = F.E i) (hj : ∀ x, L (J.ρ x) = L x)
include hf hj

theorem residual (s : Finset I) (u : Companion F J (oddLane s) neg) :
    let y := J.mask ((F.word s).val * u.x)
    J.mask y = y ∧ (F.response L * J.mask) y = signLevel K (Fintype.card I) s.card • y ∧
    F.proj L y = 0 := by
  let x := (F.word s).val*u.x
  let y := J.mask x
  have hy : J.mask y = y := J.mask_fixed (J.mask_image _)
  have hp : F.proj L y = 0 := by
    change (F.proj L * J.mask) x = _
    rw [F.proj_mask J hf L hL hj,F.proj_val]
    apply Finset.sum_eq_zero
    intro i _
    rw [show L (F.E i * x) = 0 from F.point_zero J L hL s u i,mul_zero,zero_smul]
  have hs (i : I) : F.τ i y = if i ∈ s then -y else y := by
    change F.τ i (J.mask x) = if i ∈ s then -(J.mask x) else J.mask x
    rw [Adjoint.mask_val,map_smul,map_add,← F.τ_adjoint J hf i x,
      show F.τ i x = _ from F.signed_tail J s u i]
    split
    · rw [map_neg,← neg_add,smul_neg]
    · rfl
  refine ⟨hy,?_,hp⟩
  change F.response L (J.mask y) = signLevel K (Fintype.card I) s.card • y
  rw [hy,F.response_val,hp,smul_zero,zero_sub,sum_signs s _ y hs,smul_smul,
    ← neg_smul,signLevel]
  congr 1
  ring

end Family
end
end KSFinal
