module

public import LogRank.AxisQuiet

/-! For common endpoint laws, averaging over the words erases the dependence of the endpoint on the private word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


variable [Fintype I] [Fintype B] {T : I → B → B}

theorem common_avg (h : Common T) (u v : B) (F : B → ℕ) :
    (∑ i, F (T i u)) = ∑ i, F (T i v) := by
  have ht (w : B) :
      (∑ i, F (T i w)) = ∑ z, (univ.filter (fun i => T i w = z)).card * F z := by
    rw [← sum_fiberwise univ (fun i => T i w) (fun i => F (T i w))]
    apply sum_congr rfl
    intro z _
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => congrArg F (mem_filter.mp hi).2
  simp only [ht,h u v]

theorem exceptional_bound (h : Common T) (hq : 2*d ≤ q) (hp : 0 < d)
    (u : (Fin s → Fin q) → B) (bad : B → (Fin s → Fin q) → Prop)
    (hb : ∀ z, (univ.filter (bad z)).card ≤ d^s) (v : B) (V : Finset I)
    (hv : ∀ i ∈ V, ∀ w, bad (T i (u w)) w) :
    2^s * V.card ≤ Fintype.card I := by
  have hx (w : Fin s → Fin q) :
      V.card ≤ ∑ i, if bad (T i v) w then 1 else 0 := by
    rw [← common_avg h (u w) v (fun z => if bad z w then 1 else 0),← card_filter]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,hv i hi w⟩
  have hh := sum_le_sum (s := univ) (fun w _ => hx w)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    sum_comm] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := s) hp)
  rw [mul_right_comm,← mul_pow]
  apply ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)).trans hh).trans
  apply le_trans _ (show ∑ _i : I, d^s = Fintype.card I * d^s by simp).le
  apply sum_le_sum
  intro i _
  rw [← card_filter]
  exact hb _

end LogRank.Axis
