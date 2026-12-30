import SplitFinal

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}
variable [Fintype V] {L : Submodule K (Matrix V V K)}
variable (U : Matrix V I K) (D : Matrix I V K)

omit [DecidableEq I] in
theorem reverseBracket (hu : D*U = 0) (A B : Matrix V V K) :
    D * ((A*(U*D)-(U*D)*A)*B-B*(A*(U*D)-(U*D)*A)) * U =
      D*A*U*(D*B*U)+D*B*U*(D*A*U) := by
  have hleft (Z : Matrix I V K) : D*(U*Z) = 0 := by
    rw [← Matrix.mul_assoc,hu,Matrix.zero_mul]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hleft,hu,
    Matrix.mul_zero,sub_zero,zero_sub,sub_neg_eq_add]

omit [DecidableEq I] in
theorem compressPair (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    {A B : Matrix V V K} (ha : A ∈ L) (hb : B ∈ L) :
    ∃ Z ∈ L, D*Z*U = D*A*U*(D*B*U) + D*B*U*(D*A*U) :=
  ⟨_,hc _ (hc _ ha _ h1) _ hb,reverseBracket U D hu A B⟩

theorem liftTest [CharZero K] (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    {A : Matrix V V K} (ha : A ∈ L) :
    lift U D (D*A*U) ∈ L := by
  have hi : lift U D 1 ∈ L := by simpa [lift] using h1
  have h := hc _ (hc _ hi _ ha) _ hi
  rw [twiceBracket U D hu A 1 1,Matrix.one_mul,Matrix.mul_one] at h
  simp only [lift,Matrix.mul_add,Matrix.add_mul] at h
  apply (L.smul_mem_iff (show (2:K) ≠ 0 from two_ne_zero)).mp
  rw [two_smul]
  exact h

end
end SignedBlocks
