module

public import TaperedConstruction.Ready

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

lemma D_degree (n b : ℕ) (c : ℝ) : (D n b c).natDegree ≤ n+b := by
  apply (natDegree_add_le ..).trans
  apply max_le
  · exact (natDegree_X_pow _).le
  · exact (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow]; omega)

lemma diagonal_degree (n b : ℕ) : (diagonal n b).natDegree ≤ n+b := by
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  rw [natDegree_X_pow]
  exact Nat.add_le_add_left (Finset.mem_range.mp hi).le _

variable {ι : Type*} {V : Bank ι} {s r : ℕ}

lemma corrected_degrees {A B P Q : Formal ι} {b : ℕ}
    (ha : A.natDegree ≤ b) (hb : B.natDegree ≤ b)
    (hp : P.natDegree ≤ b) (hq : Q.natDegree ≤ b) :
    ((A+(ε : Weights ι) • Q)*(B+(ε : Weights ι) • P)).natDegree ≤ b+b ∧
    (corrected ε A B P Q).natDegree ≤ b+b := by
  refine ⟨(natDegree_mul_le ..).trans (Nat.add_le_add
    ((natDegree_add_le ..).trans (max_le ha ((natDegree_smul_le _ _).trans hq)))
    ((natDegree_add_le ..).trans (max_le hb ((natDegree_smul_le _ _).trans hp)))),?_⟩
  apply (natDegree_add_le ..).trans
  exact max_le ((natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans
    (Nat.add_le_add ha hp)) ((natDegree_mul_le ..).trans (Nat.add_le_add hb hq))))
    ((natDegree_smul_le _ _).trans ((natDegree_mul_le ..).trans (Nat.add_le_add hp hq)))

namespace Widths

def factor (p : Widths) (s i : ℕ) := D (p.N s) (p.w (s+1)) (mark (p.τ s) i)

def wire (p : Widths) (s i : ℕ) (P Q : Formal ι) :=
  corrected ε (fixed (X ^ p.step s)) (fixed (p.factor s i)) P Q

variable {p : Widths}

theorem factor_degree (p : Widths) (s i : ℕ) : (p.factor s i).natDegree ≤ p.cap s :=
  (D_degree _ _ _).trans ((p.step_lower s).trans (p.step_cap s))

theorem Ready.diag_available (h : p.Ready (s+1) V) :
    diagonal (p.N s) (p.w (s+1)) ∈ available V (p.cap s) :=
  Usable.available_fixed ⟨h.diag s (Nat.lt_succ_self _),natDegree_map_le.trans
    ((diagonal_degree _ _).trans ((p.step_lower s).trans (p.step_cap s)))⟩

theorem Ready.layer (h : p.Ready (s+1) V) (hc : p.cap (s+1) ≤ r)
    {P Q : ℕ → Formal ι} (hp : ∀ i < p.w (s+1), Usable V (p.cap s) (P i))
    (hq : ∀ i < p.w (s+1), Usable V (p.cap s) (Q i)) :
    ∃ W, Build r V (p.w (s+1)) W ∧
      ∀ i < p.w (s+1), Usable W (p.cap (s+1)) (p.wire s i (P i) (Q i)) := by
  have hd (i : ℕ) (hi : i < p.w (s+1)) := corrected_degrees
    (A := (fixed (X ^ p.step s) : Formal ι)) (B := fixed (p.factor s i))
    (natDegree_map_le.trans (by rw [natDegree_X_pow]; exact p.step_cap _))
    (natDegree_map_le.trans (p.factor_degree s i)) (hp i hi).degree (hq i hi).degree
  have make (i : ℕ) (hi : i < p.w (s+1)) (W : Bank ι) (le : V ≤ W) :
      ∃ Z, Build r W 1 Z ∧ p.wire s i (P i) (Q i) ∈ Z := by
    refine ⟨_,.step (le (h.first s (Nat.lt_succ_self _)))
      (le (h.second s (Nat.lt_succ_self _) (mark (p.τ s) i))) ?_
      (le (hp i hi).mem) (le (hq i hi).mem) ?_, new_mem _ _⟩
    · have eq (a b : ℝ[X]) : (fixed a : Formal ι) * fixed b = fixed (a*b) :=
        (Polynomial.map_mul _).symm
      rw [eq]
      exact le (h.both s (Nat.lt_succ_self _) _)
    · rw [p.cap_double] at hc
      exact (hd i hi).1.trans hc
  obtain ⟨W,hw,hm⟩ := assemble (fun i => p.wire s i (P i) (Q i)) make
  rw [Nat.mul_one] at hw
  refine ⟨W,hw,fun i hi => ⟨hm i hi,?_⟩⟩
  rw [cap_double]
  exact (hd i hi).2

end Widths
end
end MultiplicationBudget.TaperedConstruction
