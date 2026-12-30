import KSFinalThirtyTwo

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


namespace Family

variable (F : Family K (Option I) A)

theorem pair_product (i j : I) :
    F.E (some i) * F.E none * (F.E (some j) * F.E none) =
    (-F.ν none) • (F.E (some i) * F.E (some j)) := by
  rw [← mul_assoc,mul_assoc (F.E (some i)),F.anti none (some j) (by simp),
    mul_neg,neg_mul,← mul_assoc (F.E (some i)),mul_assoc,F.sq,
    mul_smul_comm,mul_one,neg_smul]

/-- Omit one letter after passing to even products. In odd ambient dimension
    this gives a Clifford family with an even number of generators. -/
def pairs : Family K I A where
  E i := F.E (some i) * F.E none
  ν i := (-F.ν none)*F.ν (some i)
  nz _ := mul_ne_zero (neg_ne_zero.mpr (F.nz _)) (F.nz _)
  sq i := by rw [F.pair_product,F.sq,mul_smul]
  anti i j h := by
    rw [F.pair_product,F.pair_product,F.anti (some i) (some j) (by simpa using h),smul_neg]

theorem Z_pair (z : F.pairs.Z) (i j : Option I) :
    F.E i * F.E j * z.val = z.val * (F.E i * F.E j) := by
  have hz (k : I) :
      F.E (some k) * F.E none * z.val = z.val * (F.E (some k) * F.E none) :=
    (F.pairs.τ_fixed k z.val).mp ((F.pairs.mem_Z _).mp z.property k)
  cases i with
  | none =>
    cases j with
    | none => rw [F.sq,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    | some j => rw [F.anti _ _ (by simp),neg_mul,mul_neg,hz]
  | some i =>
    cases j with
    | none => exact hz i
    | some j =>
      apply smul_right_injective _ (neg_ne_zero.mpr (F.nz none))
      dsimp only
      have t : (F.E (some i)*F.E none * (F.E (some j)*F.E none)) * z.val =
          z.val * (F.E (some i)*F.E none * (F.E (some j)*F.E none)) := by
        rw [mul_assoc, hz j, ← mul_assoc, hz i,mul_assoc]
      rw [F.pair_product,smul_mul_assoc,mul_smul_comm] at t
      exact t

theorem pairs_words (l : List I) : (F.pairs.letters l).val =
    (l.map fun i => F.E (some i) * F.E none).prod := by
  induction l with
  | nil => simp [letters_nil]
  | cons a l ih =>
    rw [letters_cons,List.map_cons,List.prod_cons,ih]
    rfl

/-- The multiplicity operators in the even rank result commute with all
    products. This does not assume they commute with each single letter. -/
theorem resolve_odd [Fintype I] [DecidableEq I] [Invertible (2 : K)]
    (hn : Fintype.card I % 2 = 0) (x : A) :
    ∃ z : Finset I → A,
      (∀ s i j, F.E i * F.E j * z s = z s * (F.E i * F.E j)) ∧
      (∑ s : Finset I, (s.toList.map fun i => F.E (some i) * F.E none).prod * z s) = x := by
  let w := (F.pairs.centralExpansion hn).symm x
  refine ⟨fun s => (w s).val,fun s => F.Z_pair (w s),?_⟩
  simp only [← F.pairs_words]
  exact F.pairs.resolve hn x

end Family
end
end KSFinal
