module

public import StructureCompetition.Marks45.Prefix

/-!
# Monic centered polynomials as a two-row condition

NIL-SECANT-44-CHECK.md §7. Degree estimates use the complete
physical product, without differentiating or truncating the table.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure Head (n : ℕ) (f : ℝ[X]) : Prop where
  large : 2 ≤ n
  tail : (f-X^n).natDegree ≤ n-2

variable {m n k : ℕ} {f g : ℝ[X]}

theorem Head.cap (h : Head n f) : f.natDegree ≤ n := by
  have hu := (natDegree_add_le (f-X^n) (X^n)).trans
    (max_le (h.tail.trans (Nat.sub_le n 2)) (natDegree_X_pow n).le)
  rwa [sub_add_cancel] at hu

theorem Head.high (h : Head n f) {k : ℕ} (hk : n-2 < k) :
    f.coeff k = if k = n then 1 else 0 := by
  have he := coeff_eq_zero_of_natDegree_lt (h.tail.trans_lt hk)
  rw [coeff_sub,sub_eq_zero,coeff_X_pow] at he
  exact he

theorem Head.first (h : Head n f) : f.coeff n = 1 := by
  have hl := h.large
  rw [h.high (by omega),ite_eq_left rfl]

theorem Head.zero (h : Head n f) : f.coeff (n-1) = 0 := by
  have hl := h.large
  rw [h.high (by omega),ite_eq_right (by omega)]

theorem Head.degree (h : Head n f) : f.natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero h.cap (h.first.trans_ne one_ne_zero)

theorem Head.monic (h : Head n f) : f.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n h.cap h.first

theorem Head.add (h : Head n f) (hg : g.natDegree ≤ n-2) : Head n (f+g) := by
  refine ⟨h.large,?_⟩
  rw [add_sub_right_comm]
  exact (natDegree_add_le ..).trans (max_le h.tail hg)

theorem Head.sub (h : Head n f) (hg : g.natDegree ≤ n-2) : Head n (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add (by rwa [natDegree_neg])

theorem Head.mul (h : Head n f) (e : Head m g) : Head (n+m) (f*g) := by
  have hn := h.large
  have hm := e.large
  refine ⟨by omega,?_⟩
  rw [pow_add,show f*g-X^n*X^m=f*(g-X^m)+(f-X^n)*X^m by ring]
  apply (natDegree_add_le ..).trans
  refine max_le ((natDegree_mul_le.trans (Nat.add_le_add h.cap e.tail)).trans (by omega))
    ((natDegree_mul_le.trans (Nat.add_le_add h.tail (natDegree_X_pow m).le)).trans (by omega))

theorem Head.square (h : Head n f) : Head (n+n) (f^2) := by
  rw [pow_two]
  exact h.mul h

theorem physical_head (a b c : ℝ) : Head 4 (X^4+C a*X^2+C b*X+C c) := by
  refine ⟨by decide,?_⟩
  rw [show (X:ℝ[X])^4+C a*X^2+C b*X+C c-X^4=C a*X^2+C b*X+C c by ring]
  compute_degree!

end
end StructureCompetition.Marks45
