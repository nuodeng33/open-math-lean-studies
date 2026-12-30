import KSFinalExtract

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]


variable (F : Family K I A)

/-- Scalar norm of a word, including the reversal sign. -/
def factor (l : List I) : K :=
  (-1 : K)^(l.length*(l.length-1)/2) * (l.map F.ν).prod

omit [DecidableEq I] [Fintype I] in
theorem factor_cons (i : I) (l : List I) :
    F.factor (i :: l) = (-1 : K)^l.length * (F.ν i * F.factor l) := by
  have hlen : (l.length + 1) * (l.length + 1 - 1) / 2 =
      l.length + l.length * (l.length-1)/2 := by
    have h : (l.length + 1) * l.length =
        2*l.length + l.length*(l.length-1) := by
      cases l with
      | nil => simp
      | cons a xs =>
        simp only [List.length_cons,Nat.add_sub_cancel]
        ring
    rw [Nat.add_sub_cancel,h]
    omega
  simp only [factor, List.length_cons,hlen,pow_add,List.map_cons,List.prod_cons]
  ring

omit [Fintype I] [DecidableEq I] in
theorem letters_swap (i : I) (l : List I) (hi : i ∉ l) :
    (F.letters l).val * F.E i = (-1 : K)^l.length • (F.E i * (F.letters l).val) := by
  induction l with
  | nil => simp [letters_nil]
  | cons j l ih =>
    have hj : i ≠ j := fun h => hi (List.mem_cons.mpr (.inl h))
    have hl : i ∉ l := fun h => hi (List.mem_cons.mpr (.inr h))
    rw [letters_cons,mul_assoc,ih hl,mul_smul_comm,← mul_assoc,F.anti j i hj.symm,
      neg_mul,mul_assoc,List.length_cons,pow_succ,mul_smul,neg_one_smul]

omit [Fintype I] [DecidableEq I] in
theorem letters_square (l : List I) (hl : l.Nodup) :
    (F.letters l).val * (F.letters l).val = F.factor l • (1 : A) := by
  induction l with
  | nil => simp [letters_nil,factor]
  | cons j l ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hl
    rw [letters_cons,← mul_assoc, mul_assoc (F.E j),F.letters_swap j l hj,mul_smul_comm,
      ← mul_assoc (F.E j),F.sq, smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc,ih ht,
      factor_cons, mul_smul,mul_smul]

omit [DecidableEq I] [Fintype I] in
theorem factor_ne (l : List I) : F.factor l ≠ 0 := by
  induction l with
  | nil => simp [factor]
  | cons j l ih =>
    rw [factor_cons]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero (F.nz j) ih)

omit [Fintype I] [DecidableEq I] in
theorem inverse_word (s : Finset I) :
    ((F.word s)⁻¹).val = (F.factor s.toList)⁻¹ • (F.word s).val := by
  apply (F.word s).isUnit.mul_left_cancel
  rw [Units.mul_inv,mul_smul_comm,word,F.letters_square _ s.nodup_toList,
    inv_smul_smul₀ (F.factor_ne _)]

omit [DecidableEq I] [Fintype I] in
theorem factor_val (s : Finset I) :
    F.factor s.toList = (-1 : K)^(s.card*(s.card-1)/2) * ∏ i ∈ s, F.ν i := by
  simp [factor]

end Family
end
end KSFinal
