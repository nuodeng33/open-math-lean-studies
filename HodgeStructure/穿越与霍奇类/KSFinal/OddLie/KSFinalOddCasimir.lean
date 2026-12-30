import KSFinalOddDetect

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)


variable [Fintype I]

def eigen (n k : ℕ) := (((n:ℚ) - 2*(k:ℚ))^2 - (n:ℚ)) / 2

/-- Ordered pairs including the diagonal occur in the square. The
    scalar subtraction removes the diagonal and the factor halves it. -/
def casimir : Module.End ℚ A :=
  (2:ℚ)⁻¹ • ((∑ i, F.τ i)^2 - (Fintype.card I:ℚ) • (1 : Module.End ℚ A))

theorem cast_pair (n k l : ℕ) (h : (n:ℚ)-2*(k:ℚ) = -((n:ℚ)-2*(l:ℚ))) :
    n=k+l := by
  exact_mod_cast (show (n:ℚ) = (k:ℚ)+(l:ℚ) by linarith)

theorem separate (n k l : ℕ) (hn : n%2=1) (hk : k%2=0) (hl : l%2=0)
    (h : eigen n k=eigen n l) : k=l := by
  unfold eigen at h
  have he : ((n:ℚ)-2*(k:ℚ))^2 = ((n:ℚ)-2*(l:ℚ))^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · exact_mod_cast (show (k:ℚ) = (l:ℚ) by linarith)
  have := cast_pair _ _ _ he
  omega

theorem casimir_val [DecidableEq I] (x : A) :
    casimir F x =
      (2:ℚ)⁻¹ • (∑ i, ∑ k, if i=k then 0 else F.τ i (F.τ k x)) := by
  classical
  have he (i : I) :
      ∑ k, (if i=k then 0 else F.τ i (F.τ k x)) =
        (∑ k, F.τ i (F.τ k x)) - x := by
    have hh (k : I) : (if i=k then 0 else F.τ i (F.τ k x)) =
        F.τ i (F.τ k x) - (if i=k then x else 0) := by
      by_cases h : i=k
      · subst k;simp [F.τ_involution]
      simp [h]
    simp only [hh,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [casimir,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
    pow_two]
  change (2:ℚ)⁻¹ • ((∑ i, F.τ i) ((∑ i, F.τ i) x) - _) = _
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Nat.cast_smul_eq_nsmul,LinearMap.sum_apply,map_sum]
  rw [Finset.sum_comm]

variable [DecidableEq I]

theorem casimir_word (s : Finset I) :
    casimir F (F.word s).val = eigen (Fintype.card I) s.card • (F.word s).val := by
  let M := ∑ i, F.τ i
  let n := Fintype.card I
  have he : M (F.word s).val =
      ((n:ℚ)-2*((Family.label s).card:ℚ)) • (F.word s).val := by
    rw [show M = ∑ i, F.τ i from rfl,LinearMap.sum_apply]
    exact sum_signs _ _ _ (fun i => F.word_sign i s)
  rw [casimir,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    one_apply_eq_self,pow_two]
  change (2:ℚ)⁻¹ • (M (M (F.word s).val) - (n:ℚ) • (F.word s).val) = _
  rw [he,map_smul,he,smul_smul,← sub_smul,smul_smul]
  congr 1
  unfold eigen n
  rw [Family.label]
  split
  · ring
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ s)]
  ring

end OddLie
end
end KSFinal
