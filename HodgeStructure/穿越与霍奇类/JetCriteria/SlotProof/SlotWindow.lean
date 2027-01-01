import SlotShape
open Finset Polynomial Matrix
namespace Slot

variable {J : Type*} [Fintype J] {I : J → Type*}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- Nonzero over the polynomial ring, including empty rows. -/
theorem compactDegree {q n : ℕ} (M : ∀ j, Matrix (I j) (I j) ℚ[X])
    (H : ∀ l, ∃ j, Even q n j (M l) ∨ Odd q n j (M l)) :
    (∏ j, (M j).det) ≠ 0 ∧
    (∏ j, (M j).det).natDegree ≤ (q+2) * ∑ j, Fintype.card (I j) := by
  constructor
  · refine Finset.prod_ne_zero_iff.mpr ?_
    intro j _
    obtain ⟨_,B,_⟩ := assign (H j)
    exact (wedge B).1
  refine (natDegree_prod_le univ (fun j => (M j).det)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨h,B,hh⟩ := assign (H j)
  rw [(wedge B).2]
  exact (Finset.sum_le_sum (s:=univ) (fun i _ => hh i)).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm])

theorem avoid {P : ℚ[X]} (hne : P ≠ 0) (lo D : ℕ) (hd : P.natDegree ≤ D) :
    ∃ r : ℕ, lo ≤ r ∧ r ≤ lo+D ∧ P.eval (r:ℚ) ≠ 0 := by
  by_contra bad
  let f : Fin (D+1) → ℚ := fun i => ↑(lo+i.val)
  have hf : Function.Injective f := by
    intro i j h
    unfold f at h
    have he : lo+i.val = lo+j.val := by exact_mod_cast h
    exact Fin.ext (by omega)
  refine hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf ?_ ?_)
  · intro i
    by_contra he
    exact bad ⟨lo+i.val, by omega, by omega, he⟩
  rw [Fintype.card_fin]
  omega

/-- One integer in every interval of the stated length works simultaneously. -/
theorem commonCut {q n : ℕ} (M : ∀ j, Matrix (I j) (I j) ℚ[X])
    (H : ∀ l, ∃ j, Even q n j (M l) ∨ Odd q n j (M l))
    (budget : ∑ j, Fintype.card (I j) ≤ (n+1)*2^(2*q)) (lo : ℕ) :
    ∃ r : ℕ, lo ≤ r ∧ r ≤ lo+(q+2)*((n+1)*2^(2*q)) ∧
      ∀ j, ((evalRingHom (r:ℚ)).mapMatrix (M j)).det ≠ 0 := by
  obtain ⟨hne,hd⟩ := compactDegree M H
  obtain ⟨r,hr,hr',hp⟩ := avoid hne lo _ (hd.trans (Nat.mul_le_mul_left _ budget))
  refine ⟨r,hr,hr',fun j => ?_⟩
  rw [←RingHom.map_det]
  rw [eval_prod] at hp
  exact Finset.prod_ne_zero_iff.mp hp j (mem_univ _)

end Slot
