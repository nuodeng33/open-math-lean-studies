import CrownTogether

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {n h : ℕ} {z : Fin (n+1) → ℤ[X]}

def congruent (h n : ℕ) := ⨅ p : peaks h n, stair p.val (h/p.val^n)

theorem all_residues (h n : ℕ) (x : peaks h n → ℤ[X]) :
    ∃ b : ℤ[X], ∀ p : peaks h n, b - x p ∈ stair p.val (h/p.val^n) := by
  apply Ideal.exists_forall_sub_mem_ideal
  intro p q hpq
  exact separate_primes (mem_filter.mp p.property).2.1 (mem_filter.mp q.property).2.1
    (fun e => hpq (Subtype.ext e)) _ _

theorem common_iff (hh : 0 < h) (hn : 0 < n) (a : ℤ[X]) :
    commonTest h n a ↔ a ∈ congruent h n := by
  rw [congruent,Submodule.mem_iInf]
  constructor
  · intro ha p
    obtain ⟨hp,ho,hd⟩ := (mem_filter.mp p.property).2
    have he := (Nat.div_mul_cancel hd).symm
    apply ha p.val hp ho _ _ he
    apply Nat.pos_of_mul_pos_right
    rw [← he]
    exact hh
  · intro ha p hp ho q _ he
    have ha' := ha ⟨p,in_peaks hh hn hp ho he⟩
    simpa only [Nat.div_eq_of_eq_mul_left (pow_pos hp.pos n) he] using ha'

theorem adjust (hn : 0 < n) (hz : tuned h n z) (b : Fin (n+1) → ℤ[X]) :
    tuned h n (fun i => z i + (h:ℤ[X])^2 * b i) := by
  intro p hp ho q he i
  rw [add_sub_right_comm]
  apply Ideal.add_mem _ (hz _ hp ho q he i)
  have ht : (h:ℤ[X]) ∈ stair p q ^ n := by
    rw [he,Nat.cast_mul,Nat.cast_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (first _ _) _)
  apply Ideal.mul_mem_right
  rw [pow_two]
  apply (Ideal.pow_le_pow_right (show n+1 ≤ n+n by omega) :
    stair p q ^ (n+n) ≤ stair p q ^ (n+1))
  rw [pow_add]
  exact Ideal.mul_mem_mul ht ht

theorem ideal_exact (hh : 0 < h) (hb : below h n) (hn : 0 < n) (hz : tuned h n z) :
    coefficients (relations z (law h)) = congruent h n := by
  ext a
  have hv : row _ a ∈ relations (opposite z) (law h) := by
    rw [opposite_space]
    exact constant_row _ _
  have he := all_at_once hh hb hn hz hv
  rw [opposite_space,common_iff hh hn] at he
  have hc := exact_test (constant_row (relations z (law h)) a)
  simp only [proper,Fintype.card_fin] at hc
  exact hc.symm.trans he

end
end LocalArity
