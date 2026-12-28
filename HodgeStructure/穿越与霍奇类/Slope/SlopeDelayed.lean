import SlopeExample

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

namespace Delayed
open HahnSeries (single)
variable {D m : ℕ}

variable (K : Type*) [Field K] [CharZero K]

theorem real_example (hd : 0 < D) (hm : 0 < m) :
    (laurent K).Root (delayed K D m hm) := by
  let A : ℕ → PowerSeries (HahnSeries ℤ K) := fun i =>
    if i = 0 then -X^m else C (U K D)
  refine ⟨2,A,by decide,?_,?_⟩
  · intro i _
    have hge : (laurent K).ge 1 (U K D) := by
      intro _
      change 1 ≤ (single (D:ℤ) (1:K)).order
      rw [HahnSeries.order_single one_ne_zero]
      omega
    have h0 : (laurent K).ge 0 (1 : HahnSeries ℤ K) := fun _ => (laurent K).one.ge
    by_cases hh : i = 0
    · simp only [A,hh,ite_true,map_neg,coeff_X_pow]
      constructor
      · intro n
        apply (laurent K).minus
        split
        · exact h0
        · exact (laurent K).ge_zero _
      · rw [ite_eq_right (by omega : ¬(0=m)),neg_zero]
        exact (laurent K).ge_zero _
    · simp only [A,hh,ite_false,coeff_C]
      constructor
      · intro n
        split
        · exact (laurent K).ge_down hge (by decide)
        · exact (laurent K).ge_zero _
      · exact hge
  · rw [delayed_eq]
    simp [A,Finset.sum_range_succ]
    abel

theorem price (D : ℕ) (hm : 0 < m) (i : ℕ) :
    (laurent K).poles (delayed K D m hm) (m*(i+1)) = (2*i+1)*D := by
  have hn : (-(catalan i:K)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (positive i).ne')
  have hh : single (-((2*(i:ℤ)+1)*D)) (-(catalan i:K)) ≠ 0 := by
    intro h
    exact hn (HahnSeries.single_injective _ (h.trans HahnSeries.single_eq_zero.symm))
  rw [OrderFn.poles,coefficient,OrderFn.pole,ite_eq_right hh]
  change (- (single (-((2*(i:ℤ)+1)*D)) (-(catalan i:K))).order).toNat = _
  rw [HahnSeries.order_single hn, neg_neg]
  rw [show (2*(i:ℤ)+1)*D = ((↑((2*i+1)*D)):ℤ) by push_cast; rfl]
  exact Int.toNat_natCast _

theorem dark (D : ℕ) (hm : 0 < m) {i : ℕ} (hi : ¬m ∣ i) :
    (laurent K).poles (delayed K D m hm) i = 0 := by
  rw [OrderFn.poles,delayed,coeff_expand_of_not_dvd _ _ _ hi]
  simp [OrderFn.pole]

/-- For m greater than one, the entire first-order layer vanishes.
There are genuine positive poles nevertheless. -/
theorem despite (hd : 0 < D) (hm : 0 < m) (hle : 1 < m) :
    let d := (laurent K).poles (delayed K D m hm)
    d 1 = 0 ∧ 0 < d m ∧
    ∃ a b H l n : ℕ, 0 < a ∧ 0 < b ∧ b ≤ l ∧ 0 < H ∧
      sSup (rates d) = (a:ℝ)/b ∧ Line d a b H l n := by
  have h1 : (laurent K).poles (delayed K D m hm) m = D := by
    simpa using price K D hm 0
  have hp := hd.trans_eq h1.symm
  exact ⟨dark K D hm (fun h => hle.not_ge (Nat.le_of_dvd (by decide) h)),hp,
    fixed_window _ (real_example K hd hm) ⟨m,hp⟩⟩

end Delayed

end PoleSequence
end
