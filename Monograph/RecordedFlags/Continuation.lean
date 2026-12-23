module

public import RecordedFlags.Readings

@[expose] public section
namespace MultiplicationBudget.RecordedFlags
open CutRanks Variations Specialization LocalFlags ProjectiveSections Polynomial Finset
noncomputable section

variable {K : Type} [Field K] [CharZero K] {O B : ValuationSubring K}
  {P : Route K} {D E : Finset ℕ} {i j n r a b z : ℕ}

/-- All remaining gates and their actual operand lines over
one ring. The records refer to the unaltered route P. -/
structure Trail (P : Route K) (O : ValuationSubring K) (i n : ℕ)
    (D : ℕ → Finset ℕ) : Prop where
  records : ∀ j, i ≤ j → j ≤ n → Record P j O (D j)
  next : ∀ j, i ≤ j → j < n → ∃ x y z, operands P j O (D j) x y ∧
    z ∉ D j ∧ D (j+1) = insert z (D j) ∧ x+y ∈ D (j+1)

lemma next_operands (valid : P.Valid r n) (hi : i < n) (old : Record P i O D) :
    ∃ x y z, operands P i O D x y ∧ z ∉ D ∧ Record P (i+1) O (insert z D) ∧
      x+y ∈ insert z D := by
  obtain ⟨v,tab,fixed⟩ := old
  have gt := valid.gate i hi
  have f : P.f i ≠ 0 := fun e => gt.fresh (by rw [Route.product,e,zero_mul];exact zero_mem _)
  have g : P.g i ≠ 0 := fun e => gt.fresh (by rw [Route.product,e,mul_zero];exact zero_mem _)
  obtain ⟨x,hx⟩ := leading O (original_nonzero tab gt.left f)
  obtain ⟨y,hy⟩ := leading O (original_nonzero tab gt.right g)
  obtain ⟨E,sub,next,sum⟩ := operations valid hi tab fixed hx hy
  obtain ⟨z,fresh,rfl⟩ := record_insert valid hi
    (show Record P i O D from ⟨v,tab,fixed⟩) next sub
  exact ⟨x.val,y.val,z,⟨⟨x,rfl,hx⟩,⟨y,rfl,hy⟩⟩,fresh,next,sum⟩

theorem continuation (valid : P.Valid r n) (hi : i ≤ n) (old : Record P i O D) :
    ∃ V, V i = D ∧ Trail P O i n V := by
  induction hi using Nat.decreasingInduction generalizing D with
  | self =>
    exact ⟨fun _ => D,rfl,fun j lo high => (le_antisymm high lo).symm ▸ old,
      fun _ lo high => (high.not_ge lo).elim⟩
  | of_succ i hi ih =>
    obtain ⟨x,y,z,both,hz,next,sum⟩ := next_operands valid hi old
    obtain ⟨V,head,tail⟩ := ih next
    let W := fun j => if j=i then D else V j
    have eq : W i = D := ite_eq_left rfl
    have later (j : ℕ) (lt : i < j) : W j = V j := ite_eq_right lt.ne'
    refine ⟨W,eq,?_,?_⟩
    · intro j le high
      rcases le.eq_or_lt with rfl|lt
      · rwa [eq]
      rw [later _ lt]
      exact tail.records _ lt high
    intro j le high
    rw [later (j+1) (by omega)]
    rcases le.eq_or_lt with rfl|lt
    · rw [eq,head]
      exact ⟨x,y,z,both,hz,rfl,sum⟩
    rw [later _ lt]
    exact tail.next _ lt high

lemma Trail.mono {V : ℕ → Finset ℕ} (h : Trail P O i n V) (lo : i ≤ j)
    {k : ℕ} (le : j ≤ k) (high : k ≤ n) : V j ⊆ V k := by
  induction k,le using Nat.le_induction with
  | base => exact Subset.refl _
  | succ k jk ih =>
    obtain ⟨_,_,z,_,_,eq,_⟩ := h.next k (lo.trans jk) high
    rw [eq]
    exact (ih (by omega)).trans (subset_insert z _)

end
end MultiplicationBudget.RecordedFlags
