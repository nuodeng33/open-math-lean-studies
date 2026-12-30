import SplitSandwich

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}
variable [Fintype V]

def lift (U : Matrix V I K) (D : Matrix I V K) (A : Matrix I I K) :=
  U * A * D

def closed (L : Submodule K (Matrix V V K)) :=
  ∀ A ∈ L, ∀ B ∈ L, A*B - B*A ∈ L

omit [DecidableEq I] in
theorem twoStep (U : Matrix V I K) (D : Matrix I V K) (A : Matrix V V K)
    (X Y : Matrix I I K) :
    lift U D X * A * lift U D Y = lift U D (X * (D*A*U) * Y) := by
  simp only [lift,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem short (U : Matrix V I K) (D : Matrix I V K) (h : D * U = 0)
    (X Y : Matrix I I K) : lift U D X * lift U D Y = 0 := by
  unfold lift
  rw [Matrix.mul_assoc, Matrix.mul_assoc,← Matrix.mul_assoc D, ←Matrix.mul_assoc D,
      h,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]

omit [DecidableEq I] in
theorem twiceBracket (U : Matrix V I K) (D : Matrix I V K) (hu : D * U = 0)
    (A : Matrix V V K) (X Y : Matrix I I K) :
    (lift U D X * A - A * lift U D X) * lift U D Y -
        lift U D Y * (lift U D X * A - A * lift U D X) =
      lift U D (X*(D*A*U)*Y + Y*(D*A*U)*X) := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc A,short U D hu,
      ←Matrix.mul_assoc (lift U D Y) (lift U D X),short U D hu,
      Matrix.mul_zero,Matrix.zero_mul,sub_zero,zero_sub,sub_neg_eq_add,
      ←Matrix.mul_assoc (lift U D Y) A, twoStep, twoStep]
  simp only [lift,Matrix.mul_add,Matrix.add_mul]

omit [DecidableEq I] in
theorem fromCrossing {L : Submodule K (Matrix V V K)}
    (U : Matrix V I K) (D : Matrix I V K) (hu : D * U = 0)
    (A : Matrix V V K) (ha : A ∈ L) (hc : closed L)
    (inL : ∀ X ∈ J, lift U D X ∈ L)
    (back : ∀ X ∈ J, ∀ Y ∈ J, lift U D (X*(D*A*U)*Y+Y*(D*A*U)*X) ∈ L →
      X*(D*A*U)*Y+Y*(D*A*U)*X ∈ J) :
    sandwich J (D * A * U) := by
  intro X hx Y hy
  apply back X hx Y hy
  rw [←twiceBracket U D hu]
  exact hc _ (hc _ (inL X hx) _ ha) _ (inL Y hy)

end
end SignedBlocks
