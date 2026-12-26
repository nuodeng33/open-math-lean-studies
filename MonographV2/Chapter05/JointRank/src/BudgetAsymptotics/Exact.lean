module

public import BudgetAsymptotics.Gates
public import BudgetAsymptotics.LocalImage
public import MatrixCertificates.DegreeSixAlgebraic

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Circuit
open Polynomial
noncomputable section

open AlgebraicBoundary

variable {r n m : ℕ} {σ : Type*} [Fintype σ]

def coefficients (r : ℕ) (p : (Param σ)[X]) : Fin (r+1) → Param σ :=
  fun i => p.coeff i

/-- The output is centered by subtracting the base value. The final
coefficient can be included by adding a free weight on the retained top power. -/
structure Regular (r n : ℕ) (e : σ) (p : (Param σ)[X]) : Prop where
  run : Schedule r (MvPolynomial.X e) (start (Param σ)) n p
  bounded : p.natDegree ≤ r
  center : coords (coefficients r p) 0 = 0
  derivative : Full e (coefficients r p)

/-- One deformation parameter works for every target. Both the original
program and its overall readout scaling are retained. -/
theorem Regular.realize {e : σ} {p : (Param σ)[X]} (h : Regular r n e p) :
    ∃ t : ℝ, 0 < t ∧ ∀ f : ℝ[X], f.natDegree ≤ r →
      ∃ (x : Point σ) (a : ℝ), x e = t ∧ 0 < a ∧
        p.map (MvPolynomial.eval x) = a • f ∧ Capped r (inputs ℝ) n f := by
  obtain ⟨t,ht,hs⟩ := h.derivative.rescaled h.center
  refine ⟨t,ht,fun f hf => ?_⟩
  obtain ⟨x,a,ha,he,hx⟩ := hs (fun j => f.coeff j.val)
  have hε : MvPolynomial.eval x (MvPolynomial.X e) ≠ 0 := by rw [MvPolynomial.eval_X,he]; exact ht.ne'
  have eq : p.map (MvPolynomial.eval x) = a • f := by
    ext k
    rcases le_or_gt k r with hk|hk
    · rw [Polynomial.coeff_map,AddMonoidAlgebra.coeff_smul_apply]
      exact congrFun hx ⟨k,by omega⟩
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_map_le.trans h.bounded).trans_lt hk),
          coeff_eq_zero_of_natDegree_lt (((natDegree_smul_le _ _).trans hf).trans_lt hk)]
  refine ⟨x,a,he,ha,eq,?_⟩
  have prog := (h.run.specialize _ hε (preserves_start _)).smul a⁻¹
  rwa [eq,inv_smul_smul₀ ha.ne'] at prog

def Through (m r : ℕ) : Prop :=
  ∀ f : ℝ[X], f.natDegree ≤ r → ∃ n ≤ m, Capped r (inputs ℝ) n f

theorem Regular.through {e : σ} {p : (Param σ)[X]} (h : Regular r n e p) (hn : n ≤ m) :
    Through m r := by
  obtain ⟨_,_,hp⟩ := h.realize
  intro f hf
  obtain ⟨_,_,_,_,_,run⟩ := hp f hf
  exact ⟨n,hn,run⟩

theorem Through.exact {s : ℕ} (h : Through m r) (hs : s ≤ r) (v : Fin (s+1) → ℝ)
    (hv : v (Fin.last s) ≠ 0) : v ∈ exactOutputs m s := by
  let p : ℝ[X] := ∑ i : Fin (s+1), C (v i) * X ^ i.val
  have hd : p.natDegree ≤ s := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
  have hcoeff (i : Fin (s+1)) : v i = p.coeff i.val := by
    unfold p
    rw [finsetSum_coeff,Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow,ite_eq_right (fun e => hj (Fin.ext e.symm))]
    · simp
  obtain ⟨k,hk,run⟩ := h p (hd.trans hs)
  have he := hcoeff (Fin.last s)
  rw [he] at hv
  exact ⟨by rwa [he],p,k,hk,run.computes,le_antisymm hd (le_natDegree_of_ne_zero hv),hcoeff⟩

theorem Through.dense {s : ℕ} (h : Through m r) (hs : s ≤ r) : DenseAt m s :=
  fun v hv => subset_closure (h.exact hs v hv)

theorem Through.le_boundary (h : Through m r) : r ≤ d m ∧ r ≤ D m := by
  have h₁ := (d_greatest _).2 (h.dense le_rfl)
  exact ⟨h₁,h₁.trans (d_le_D _)⟩

end
end MultiplicationBudget.BudgetAsymptotics.Circuit
