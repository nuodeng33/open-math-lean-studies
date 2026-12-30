import KSFinalFrobenius

namespace KSFinal
noncomputable section
open Forms
variable {K N I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] [DecidableEq N]

namespace Family
variable (F : Family K I (Square K N))


/-- Left and right actions are kept separately. -/
def side : I ⊕ I → Module.End K (Square K N) :=
  Sum.elim (fun i => LinearMap.mulLeft K (F.E i)) (fun i => LinearMap.mulRight K (F.E i))

def sideSquare : I ⊕ I → K := Sum.elim F.ν F.ν

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem side_nz (i : I ⊕ I) : F.sideSquare i ≠ 0 := by
  cases i <;> exact F.nz _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem side_sq (i : I ⊕ I) (x : Square K N) :
    F.side i (F.side i x) = F.sideSquare i • x := by
  cases i with
  | inl i =>
    change F.E i * (F.E i * x) = F.ν i • x
    rw [← mul_assoc,F.sq,smul_mul_assoc,one_mul]
  | inr i =>
    change x * F.E i * F.E i = F.ν i • x
    rw [mul_assoc,F.sq,mul_smul_comm,mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem side_pair (i j : I ⊕ I) :
    (∀ x, F.side i (F.side j x) = F.side j (F.side i x)) ∨
    (∀ x, F.side i (F.side j x) = -(F.side j (F.side i x))) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i=j
      · subst j
        exact Or.inl fun _ => rfl
      right
      intro x
      change F.E i*(F.E j*x) = -(F.E j*(F.E i*x))
      rw [← mul_assoc,F.anti _ _ h,neg_mul,mul_assoc]
    | inr j => exact Or.inl fun x => (mul_assoc _ _ _).symm
  | inr i =>
    cases j with
    | inl j => exact Or.inl fun x => mul_assoc _ _ _
    | inr j =>
      by_cases h : i=j
      · subst j
        exact Or.inl fun _ => rfl
      right
      intro x
      change x*F.E j*F.E i = -(x*F.E i*F.E j)
      rw [mul_assoc,F.anti _ _ (Ne.symm h),mul_neg,mul_assoc]

theorem left_right_exists [Fintype I] :
    ∃ G : Energy K (Square K N), ∀ i, G.similar (F.side i) |F.sideSquare i| :=
  Energy.simultaneous F.side F.sideSquare F.side_nz F.side_sq F.side_pair (Energy.frobenius K N)

end Family

end
end KSFinal
