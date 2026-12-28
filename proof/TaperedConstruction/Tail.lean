module

public import TaperedConstruction.AllDirections

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {ι : Type*} {V : Bank ι} {a n r : ℕ} {P : Formal ι}

theorem initial_span (hp : ∀ i ≤ a, X^i ∈ V) (hd : P.natDegree ≤ a) : P ∈ V := by
  rw [P.as_sum_range_C_mul_X_pow' (by omega : P.natDegree < a+1)]
  refine V.sum_mem fun j hj => ?_
  rw [←smul_eq_C_mul]
  exact V.smul_mem _ (hp _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem tail_horner (hp : ∀ i ≤ a, X^i ∈ V) (hd : P.natDegree ≤ n*a) (hr : n*a ≤ r) :
    ∃ W, Build r V n W ∧ P ∈ W := by
  induction n generalizing P with
  | zero =>
    rw [Nat.zero_mul] at hd
    exact ⟨V,.stay _,initial_span hp (hd.trans (Nat.zero_le a))⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hd hr
    have dq : (P /ₘ X^a).natDegree ≤ n*a := by
      rw [natDegree_divByMonic P (monic_X_pow a),natDegree_X_pow]
      omega
    have hm := initial_span (P := P %ₘ X^a) hp (by
      simpa only [natDegree_X_pow] using natDegree_modByMonic_le P (monic_X_pow a))
    obtain ⟨U,bu,hq⟩ := ih dq (by omega)
    have deg : (X^a * (P /ₘ X^a)).natDegree ≤ r := by
      apply (natDegree_mul_le ..).trans
      rw [natDegree_X_pow]
      omega
    have bw := Build.gate (bu.include (hp a le_rfl)) hq deg
    refine ⟨_,bu.then_do bw,?_⟩
    have hs := Submodule.add_mem _ (bw.include (bu.include hm)) (new_mem _ _)
    rwa [modByMonic_add_div] at hs

def tailBlock (r a : ℕ) : Formal (Fin (r+1)) :=
  ∑ j : Fin (r+1), if a ≤ j.val then knob j • X^(j.val-a) else 0

lemma tail_degree (r a : ℕ) : (tailBlock r a).natDegree ≤ r-a := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  split
  · exact (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  · simp

lemma tail_origin (r a : ℕ) : origin (tailBlock r a) = 0 := by
  rw [tailBlock,origin_sum]
  apply Finset.sum_eq_zero
  intro j _
  split <;> simp [knob]

lemma tail_direction (a : ℕ) (j : Fin (r+1)) :
    variation j (tailBlock r a) = if a ≤ j.val then X^(j.val-a) else 0 := by
  rw [tailBlock,variation_sum,Finset.sum_eq_single j]
  · split <;> simp [origin]
  · intro k _ hk
    split <;> simp [Ne.symm hk]
  · simp

theorem final_shift (a : ℕ) (j : Fin (r+1)) :
    variation j (X^a * tailBlock r a) = if a ≤ j.val then X^j.val else 0 := by
  rw [variation_mul,tail_origin,mul_zero,zero_add,tail_direction]
  have he : origin (X^a : Formal (Fin (r+1))) = X^a := by simp [origin]
  rw [he]
  split
  next h => rw [←pow_add,Nat.add_sub_of_le h]
  · rw [mul_zero]
end
end MultiplicationBudget.TaperedConstruction
