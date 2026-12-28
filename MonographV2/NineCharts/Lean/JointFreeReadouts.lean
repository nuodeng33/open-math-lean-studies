import SourceDimension
import QuarterRankPhysicalFinal
import FirstRank.Cut
import StagesB.Exchange
import StagesB.Naturality

/-! The two low readouts are freely variable. Appending a fresh
indeterminate in one of these slots raises the coordinate rank by one. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

open StagesB
variable {E : Type} [Field E] [CharZero E]

def freeAt (z : Source E) (k : ℕ) : Source (RatFunc E) :=
  fun i => if i.val = k then RatFunc.X else algebraMap E (RatFunc E) (z i)

theorem add_parameter (z : Source E) {k n : ℕ} (hk : k < 31)
    (h : (n:ℕ∞) ≤ trRank (firstSlots k z)) :
    ((n+1 : ℕ):ℕ∞) ≤ trRank (firstSlots (k+1) (freeAt z k)) := by
  obtain ⟨u,hu,sub⟩ := independent_in h
  let q : Unit ⊕ Fin n → RatFunc E :=
    Sum.elim (fun _ => RatFunc.X) (algebraMap E (RatFunc E) ∘ u)
  have hi : AlgebraicIndependent ℚ q := FirstRank.extended hu
  let e := Fintype.equivOfCardEq (α:=Fin (n+1)) (β:=Unit ⊕ Fin n) (by simp [Nat.add_comm])
  have mem (a : Unit ⊕ Fin n) : q a ∈ firstSlots (k+1) (freeAt z k) := by
    cases a with
    | inl =>
      refine ⟨⟨k,hk⟩,Nat.lt_succ_self _,?_⟩
      exact ite_eq_left rfl
    | inr i =>
      obtain ⟨j,hj,ej⟩ := sub i
      refine ⟨j,Nat.lt_succ_of_lt hj,?_⟩
      change freeAt z k j = algebraMap E (RatFunc E) (u i)
      rw [freeAt,ite_eq_right (ne_of_lt hj),ej]
  exact readout_rank (hi.comp _ e.injective)
    (fun i => IntermediateField.subset_adjoin _ _ (mem (e i)))

omit [CharZero E] in
theorem free_high (z : Source E) {k : ℕ} (hk : k = 11 ∨ k = 12)
    {i : Fin 31} (hi : 13 ≤ i.val) :
    freeAt z k i = algebraMap E (RatFunc E) (z i) :=
  ite_eq_right (show i.val ≠ k by omega)

omit [CharZero E] in
theorem free_exchange (z : Source E) {k : ℕ} (hk : k = 11 ∨ k = 12) :
    exchange (freeAt z k) = freeAt (exchange z) k := by
  funext i
  rcases hk with rfl|rfl <;> fin_cases i <;> rfl

theorem move_rows (z : Source E) (a : ℕ) (ha : a = 11 ∨ a = 12)
    (h : ZeroRows z) : ZeroRows (freeAt z a) := by
  have hz : ZeroRows (algebraMap E (RatFunc E) ∘ z) := by
    constructor
    · intro i
      have e := congrArg (algebraMap E (RatFunc E)) (h.1 i)
      fin_cases i <;> simp only [mRow,map_add,map_mul,map_pow,map_zero,map_ofNat,
        Function.comp_apply] at e ⊢ <;> exact e
    intro i
    have e := congrArg (algebraMap E (RatFunc E)) (h.2 i)
    fin_cases i <;> simp only [hRow,map_add,map_mul,map_sub,map_pow,map_zero,map_ofNat,map_neg,
      Function.comp_apply] at e ⊢ <;> exact e
  constructor
  · intro j
    have e := hz.1 j
    rcases ha with rfl|rfl <;> fin_cases j <;> exact e
  intro j
  have e := hz.2 j
  rcases ha with rfl|rfl <;> fin_cases j <;> exact e

#print axioms add_parameter
#print axioms move_rows
end
end MultiplicationBudget.BReflection.SourceDimension
