import SplitRank

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}

variable {B : Type*} {b : I → B} [Fintype V]
variable {L : Submodule K (Matrix V V K)}

def pool (b : I → B) (U : Matrix V I K) (D : Matrix I V K)
    (L : Submodule K (Matrix V V K)) : Submodule K (Matrix I I K) where
  carrier := {X | fits b X ∧ lift U D X ∈ L}
  zero_mem' := by
    change fits b 0 ∧ lift U D 0 ∈ L
    exact ⟨⟨fun _ _ _ => rfl,transpose_zero⟩,by simp [lift]⟩
  add_mem' := by
    intro X Y hx hy
    change fits b X ∧ lift U D X ∈ L at hx
    change fits b Y ∧ lift U D Y ∈ L at hy
    change fits b (X+Y) ∧ lift U D (X+Y) ∈ L
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i j h
      rw [Matrix.add_apply,hx.1.1 i j h,hy.1.1 i j h,add_zero]
    · rw [transpose_add,hx.1.2,hy.1.2]
    · simpa only [lift,Matrix.mul_add,Matrix.add_mul] using L.add_mem hx.2 hy.2
  smul_mem' := by
    intro c X hx
    change fits b X ∧ lift U D X ∈ L at hx
    change fits b (c • X) ∧ lift U D (c • X) ∈ L
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i j h
      rw [Matrix.smul_apply,hx.1.1 i j h,smul_zero]
    · rw [transpose_smul,hx.1.2]
    · simpa only [lift,Matrix.mul_smul,Matrix.smul_mul] using L.smul_mem c hx.2

def tests (U : Matrix V I K) (D : Matrix I V K)
    (s : Set (Matrix V V K)) : Submodule K (Matrix I I K) :=
  Submodule.span K (insert 1 ((fun A => D*A*U) '' s))

omit [Fintype V] in
theorem fromUnit (U : Matrix V I K) (D : Matrix I V K)
    (h1 : U*D ∈ L) : 1 ∈ pool b U D L := by
  change fits b 1 ∧ lift U D 1 ∈ L
  refine ⟨⟨?_,transpose_one⟩,by simpa [lift] using h1⟩
  intro i j hij
  have h : i ≠ j := fun he => hij (congrArg b he)
  simp [h]

variable [CharZero K]
theorem initial (U : Matrix V I K) (D : Matrix I V K)
    (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (s : Set (Matrix V V K)) (ha : ∀ A ∈ s, A ∈ L ∧ fits b (D*A*U)) :
    tests U D s ≤ pool b U D L := by
  have hone : 1 ∈ pool b U D L := fromUnit U D h1
  apply Submodule.span_le.mpr
  rintro _ (rfl|⟨A,hA,rfl⟩)
  · exact hone
  have h := compression (b:=b) (J:=pool b U D L) U D hu A (ha A hA).1 hc
    (fun _ => Iff.rfl) (ha A hA).2 1 hone 1 hone
  simp only [Matrix.one_mul,Matrix.mul_one] at h
  exact halve h

omit [Fintype I] [CharZero K] in
theorem upDiag {J' : Submodule K (Matrix I I K)} (h : J ≤ J') (hs : separates J) :
    separates J' := by
  intro i j hn
  obtain ⟨d,hd,hd'⟩ := hs i j hn
  exact ⟨d,h hd,hd'⟩

omit [Fintype I] [CharZero K] [DecidableEq I] in
theorem upEdge {J' : Submodule K (Matrix I I K)} (h : J ≤ J') (hc : joins J b) :
    joins J' b := by
  intro i j he
  have ho : ∀ ⦃i j⦄, linked J i j → linked J' i j := by
    rintro i j ⟨X,hx,hs,hn⟩
    exact ⟨X,h hx,hs,hn⟩
  exact Relation.ReflTransGen.mono ho i j (hc i j he)

end
end SignedBlocks
