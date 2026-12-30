import SplitLift

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}
variable {B : Type*} {b : I → B}

def respects (b : I → B) (X : Matrix I I K) :=
  ∀ i j, b i ≠ b j → X i j = 0

def fits (b : I → B) (X : Matrix I I K) :=
  respects b X ∧ X.transpose = X

omit [DecidableEq I] in
theorem blockProduct (hx : respects b X) (hy : respects b Y) : respects b (X*Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : b i = b k
  · rw [hy k j (fun e => hij (h.trans e)),mul_zero]
  · rw [hx i k h,zero_mul]

omit [DecidableEq I] in
theorem combine (hx : fits b X) (hz : fits b Z) (hy : fits b Y) :
    fits b (X*Z*Y + Y*Z*X) := by
  constructor
  · intro i j h
    rw [Matrix.add_apply,blockProduct (blockProduct hx.1 hz.1) hy.1 i j h,
      blockProduct (blockProduct hy.1 hz.1) hx.1 i j h,add_zero]
  · rw [transpose_add,transpose_mul,transpose_mul,transpose_mul,transpose_mul,
      hx.2,hy.2,hz.2,add_comm,Matrix.mul_assoc,Matrix.mul_assoc]

variable [Fintype V]
omit [DecidableEq I] in
theorem compression {L : Submodule K (Matrix V V K)}
    (U : Matrix V I K) (D : Matrix I V K) (hu : D * U = 0)
    (A : Matrix V V K) (ha : A ∈ L) (hc : closed L)
    (hc' : ∀ X, X ∈ J ↔ fits b X ∧ lift U D X ∈ L)
    (hp : fits b (D*A*U)) :
    sandwich J (D*A*U) := by
  apply fromCrossing U D hu A ha hc (fun X hx => ((hc' X).mp hx).2)
  intro X hx Y hy h
  exact (hc' _).mpr ⟨combine ((hc' X).mp hx).1 hp ((hc' Y).mp hy).1,h⟩

theorem restoreFamily [CharZero K] {L : Submodule K (Matrix V V K)}
    (U : Matrix V I K) (D : Matrix I V K) (hu : D * U = 0)
    (hc : closed L) (hc' : ∀ X, X ∈ J ↔ fits b X ∧ lift U D X ∈ L)
    (h1 : 1 ∈ J) (s : Set (Matrix V V K))
    (ha : ∀ A ∈ s, A ∈ L ∧ fits b (D*A*U))
    (hz : Z ∈ Submodule.span K ((fun A => D*A*U) '' s))
    (hm : ∀ X ∈ J, Z*X = X*Z)
    (hi : Function.Injective (fun X : Matrix I I K => X*Z)) :
    jordan J := by
  refine restore h1 (linearity ?_ hz) hm hi
  rintro _ ⟨A,hA,rfl⟩
  exact compression U D hu A (ha A hA).1 hc hc' (ha A hA).2

end
end SignedBlocks
