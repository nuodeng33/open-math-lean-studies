module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Tactic.Ring

/-! The Jacobian criterion in characteristic zero, in the direction used
for the two degeneration maps. -/
@[expose] public section
namespace MultiplicationBudget.PencilJac
noncomputable section
open MvPolynomial Matrix
set_option maxHeartbeats 1200000
variable {n : ℕ}
abbrev Forms (n : ℕ) := Fin n → MvPolynomial (Fin n) ℚ

def jacobian (f : Forms n) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℚ) :=
  fun i j => pderiv j (f i)

theorem chain (f : Forms n) (p : MvPolynomial (Fin n) ℚ) (j : Fin n) :
    pderiv j (aeval f p) = ∑ i : Fin n, aeval f (pderiv i p) * pderiv j (f i) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul,aeval_X,pderiv_mul,hp,Finset.sum_mul]
    simp only [pderiv_mul,pderiv_X,map_add,map_mul,aeval_X,add_mul,Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [Pi.single_apply,apply_ite]

theorem derivative_degree (i : Fin n) (p : MvPolynomial (Fin n) ℚ)
    (h : 0 < p.totalDegree) : (pderiv i p).totalDegree < p.totalDegree := by
  rw [totalDegree]
  apply (Finset.sup_lt_iff h).mpr
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have t := le_totalDegree (p:=p) (s:=m + Finsupp.single i 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  simp [Finsupp.sum_add_index'] at t
  exact t

theorem constant_of_zero_derivatives (p : MvPolynomial (Fin n) ℚ)
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  ext m
  rw [coeff_C]
  split
  · rename_i hm
    rw [hm]
  · rename_i hm
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    let d := m - Finsupp.single i 1
    have hd : d + Finsupp.single i 1 = m :=
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
    have hh := congrArg (fun q : MvPolynomial (Fin n) ℚ => q.coeff d) (h i)
    change (pderiv i p).coeff d = (0 : MvPolynomial (Fin n) ℚ).coeff d at hh
    rw [coeff_pderiv,hd] at hh
    change p.coeff m * (↑(d i) + 1) = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.succ_ne_zero (d i))

theorem independent_of_det (f : Forms n) (hn : (jacobian f).det ≠ 0) :
    AlgebraicIndependent ℚ f := by
  apply algebraicIndependent_iff.mpr
  intro p
  induction p using WellFounded.induction (measure MvPolynomial.totalDegree).wf with
  | h p ih =>
    intro hp
    have hg : (fun i : Fin n => aeval f (pderiv i p)) = 0 := by
      apply Matrix.eq_zero_of_vecMul_eq_zero hn
      funext j
      change (∑ i : Fin n, aeval f (pderiv i p) * pderiv j (f i)) = 0
      rw [←chain,hp,map_zero]
    have hc : p = C (p.coeff 0) := by
      by_cases hd : p.totalDegree = 0
      · exact totalDegree_eq_zero_iff_eq_C.mp hd
      apply constant_of_zero_derivatives
      intro i
      exact ih _ (derivative_degree i p (Nat.pos_of_ne_zero hd)) (congrFun hg i)
    rw [hc,aeval_C,algebraMap_eq] at hp
    exact hc.trans hp

#print axioms independent_of_det
end
end MultiplicationBudget.PencilJac
