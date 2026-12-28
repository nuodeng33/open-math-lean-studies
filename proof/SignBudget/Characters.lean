module

public import SignBudget.Monomials
public import SignBudget.CyclicEval

@[expose] public section

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil

open Matrix

section Linear
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {v e : ι → ℝ} {x : ℝ}

theorem char_iff :
    A.charpoly.eval x = 0 ↔ ∃ v : ι → ℝ, v ≠ 0 ∧ v ᵥ* A = x • v := by
  have eq : scalar ι x = x • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [h,scalar_apply]
  rw [eval_charpoly, ← exists_vecMul_eq_zero_iff,eq]
  simp only [vecMul_sub,vecMul_smul,vecMul_one,sub_eq_zero,eq_comm (a := x • _)]

private theorem pair_pow {w : ι → ℝ} (h : w ᵥ* A = x • w) (n : ℕ) :
    w ⬝ᵥ ((A^n) *ᵥ e) = x^n * (w ⬝ᵥ e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec,dotProduct_mulVec,h,smul_dotProduct,ih,
      smul_eq_mul,pow_succ',mul_assoc]

theorem cyclic_nonzero (hK : (krylov A e).det ≠ 0) (h : v ᵥ* A = x • v) (hv : v ≠ 0) :
    v ⬝ᵥ e ≠ 0 := by
  intro hzero
  apply hv
  apply vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hK))
  change v ᵥ* krylov A e = (0 : ι → ℝ) ᵥ* krylov A e
  rw [zero_vecMul]
  ext j
  change v ⬝ᵥ ((A^((Fintype.equivFin ι j).val)) *ᵥ e) = 0
  rw [pair_pow h, hzero,mul_zero]

theorem cyclic_scalar (hK : (krylov A e).det ≠ 0) (h : v ᵥ* A = x • v)
    (hv : v ≠ 0) (B : Matrix ι ι ℝ) (hb : Commute B A) :
    v ᵥ* B = (((v ᵥ* B) ⬝ᵥ e)/(v ⬝ᵥ e)) • v := by
  let c := ((v ᵥ* B) ⬝ᵥ e)/(v ⬝ᵥ e)
  have hw : (v ᵥ* B) ᵥ* A = x • (v ᵥ* B) := by
    rw [vecMul_vecMul,hb.eq,← vecMul_vecMul,h,smul_vecMul]
  by_contra e'
  have hh : (v ᵥ* B - c • v) ᵥ* A = x • (v ᵥ* B - c • v) := by
    rw [sub_vecMul,hw,smul_vecMul,h,smul_sub,smul_comm c]
  apply cyclic_nonzero hK hh (sub_ne_zero.mpr e')
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (cyclic_nonzero hK h hv)).symm

end Linear

namespace Rules
variable {r d : ℕ} (P : Rules d r) (w : Fin r → Word r → ℝ)
  {v : Grid d r → ℝ} {x : ℝ}

/-- Common eigenvalues are evaluations at a single real point. -/
theorem characters {z : Fin r → ℝ}
    (h : ∀ i, v ᵥ* P.action w (unitWord i 1) = z i • v) (a : Word r) :
    v ᵥ* P.action w a = monomialValue z a • v := by
  induction a using Finsupp.induction_linear with
  | zero => simp [action_zero,monomialValue]
  | add a b ha hb =>
    rw [← action_add, ← vecMul_vecMul, ha, smul_vecMul, hb,smul_smul,value_add]
  | single i k =>
    induction k with
    | zero => simp [action_zero,monomialValue]
    | succ j ih =>
      rw [Finsupp.single_add,← action_add,← vecMul_vecMul,ih,smul_vecMul,value_add]
      change _ • (v ᵥ* P.action w (unitWord i 1)) =
        (_ * monomialValue z (unitWord i 1)) • v
      rw [h,value_unit,pow_one,smul_smul]

theorem char_root_of_solution {z : Fin r → ℝ} (h : P.solves w z) (F : Form r) :
    (P.polyAction w (RingHom.id ℝ) F).charpoly.eval (MvPolynomial.eval z F) = 0 := by
  have hp : probe d z ⬝ᵥ P.nf w 0 = 1 := by
    rw [nf_value _ _ h]
    simp [monomialValue]
  refine char_iff.mpr ⟨probe d z,fun hh => ?_,?_⟩
  · simp [hh] at hp
  · rw [poly_eigen _ _ _ _ h,MvPolynomial.eval₂_id]

/-- If the vector for the constant monomial is cyclic, every real
characteristic root is the value at a real solution of the rules. -/
theorem solution_of_char_root (F : Form r)
    (hK : (krylov (P.polyAction w (RingHom.id ℝ) F) (P.nf w 0)).det ≠ 0)
    (hx : (P.polyAction w (RingHom.id ℝ) F).charpoly.eval x = 0) :
    ∃ z : Fin r → ℝ, P.solves w z ∧ MvPolynomial.eval z F = x := by
  obtain ⟨v,hv,h⟩ := char_iff.mp hx
  let e := P.nf w 0
  have he : v ⬝ᵥ e ≠ 0 := cyclic_nonzero hK h hv
  let z (i : Fin r) := ((v ᵥ* P.action w (unitWord i 1)) ⬝ᵥ e)/(v ⬝ᵥ e)
  have hz (a : Word r) : v ᵥ* P.action w a = monomialValue z a • v :=
    P.characters w (fun i => cyclic_scalar hK h hv _ (P.poly_comm w _ F _)) a
  have mono (a : Word r) : v ⬝ᵥ P.nf w a = monomialValue z a * (v ⬝ᵥ e) := by
    rw [show P.nf w a = P.action w a *ᵥ e from by
      unfold e; rw [action_nf,add_zero], dotProduct_mulVec, hz, smul_dotProduct]
    rfl
  refine ⟨z,?_,?_⟩
  · intro i
    have hpow := mono (unitWord i d)
    rw [P.nf_any w _ i le_rfl,dotProduct_sum,value_unit] at hpow
    apply mul_right_cancel₀ he
    rw [← hpow,Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dotProduct_smul,tsub_self,zero_add,mono,smul_eq_mul,mul_assoc]
  · apply mul_right_cancel₀ he
    have hx' := congrArg (fun f => f ⬝ᵥ e) h
    rw [polyAction,vecMul_sum,sum_dotProduct,smul_dotProduct,smul_eq_mul] at hx'
    rw [MvPolynomial.eval_eq',Finset.sum_mul, ← hx']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [vecMul_smul,hz,smul_smul,smul_dotProduct,smul_eq_mul,RingHom.id_apply]
    rfl

end Rules
end SignBudget.Pencil
