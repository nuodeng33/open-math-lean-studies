module

public import RA18.SparseIndexRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The same nonnegative prices control both families in the chart.
No extra support hypothesis is imposed on these prices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {Q : Chart ι r} {g : ℝ} {u : Fin r → ℝ} {v : Q.J → ℝ}

structure Prices (Q : Chart ι r) (u : Fin r → ℝ) where
  z : Q.tests → Fin r → ℝ
  h : ∀ S, Chosen Q u S (z S)
  p : Q.tests → ℝ
  cert : Joint.Certificate Q.A Q.w z p

theorem prices_exist (h : Normal Q g u v) : Nonempty (Prices Q u) := by
  choose z hz using choose_one h
  obtain ⟨p,hp⟩ := Joint.certificate Q.hm
    (z := z) (fun S => ⟨(hz S).nonzero,(hz S).null⟩)
  exact ⟨z,hz,p,hp⟩

namespace Prices

variable (P : Prices Q u)

def X : Matrix (Fin r) Q.tests ℝ := Matrix.of fun i S => Real.sqrt (P.p S) * P.z S i

def B : Matrix Q.J Q.tests ℝ := Matrix.of fun j S => Real.sqrt (P.p S) * Q.tail S (P.z S) j

def val (i : ι) (S : Q.tests) := (Q.A *ᵥ P.z S) i

def dev (i : ι) (S : Q.tests) := Joint.select S.val Q.w i * P.val i S

theorem centered (i k : ι) :
    ∑ S, P.p S * (P.dev i S * P.val k S) = 0 := by
  have hs := congrArg (fun a : Fin r → ℝ => Q.A k ⬝ᵥ a)
    (show (fun j => ∑ S, P.p S * (P.dev i S * P.z S j)) = 0 from
      funext (P.cert.balance i))
  rw [dotProduct_zero] at hs
  refine Eq.trans ?_ hs
  unfold val
  simp only [mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun S _ => by ring

theorem variance (i : ι) : ∑ S, P.p S * (P.dev i S)^2 = Q.w i * (1-Q.w i) := by
  have he : (∑ S, P.p S * (P.dev i S)^2) =
      (1-2*Q.w i) * (∑ S, P.p S * (P.dev i S * P.val i S)) +
        Q.w i * (1-Q.w i) * (∑ S, P.p S * (P.val i S)^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    unfold dev Joint.select
    split <;> ring
  rw [he,P.centered,show (∑ S, P.p S * (P.val i S)^2) = 1 from P.cert.unit i,
    mul_one,mul_zero,zero_add]

theorem valuated (i : ι) : sq (fun S => Real.sqrt (P.p S)*P.val i S) = 1 := by
  refine Eq.trans ?_ (P.cert.unit i)
  exact sum_congr rfl fun S _ => by rw [mul_pow,Real.sq_sqrt (P.cert.nonneg S)];rfl

theorem weighted (i : ι) : sq (fun S => Real.sqrt (P.p S)*P.dev i S) = Q.w i*(1-Q.w i) := by
  refine Eq.trans ?_ (P.variance i)
  exact sum_congr rfl fun S _ => by rw [mul_pow,Real.sq_sqrt (P.cert.nonneg S)]

theorem X_eq (i : Fin r) :
    P.X i = Real.sqrt (Q.d i) • (fun S => Real.sqrt (P.p S)*P.val (Q.lead i) S) := by
  funext S
  change Real.sqrt (P.p S)*P.z S i =
    Real.sqrt (Q.d i) * (Real.sqrt (P.p S)*(Q.A *ᵥ P.z S) (Q.lead i))
  rw [mul_left_comm (Real.sqrt (Q.d i))]
  exact congrArg (fun z => Real.sqrt (P.p S)*z) (Q.scaled (P.z S) i).symm

theorem B_eq (j : Q.J) :
    P.B j = (Real.sqrt (1-Q.e j))⁻¹ • (fun S => Real.sqrt (P.p S)*P.dev j.val S) := by
  funext S
  simp only [B,Matrix.of_apply,dev,val,Chart.tail,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem X_orthogonal_B (i : Fin r) (j : Q.J) : P.X i ⬝ᵥ P.B j = 0 := by
  rw [P.X_eq,P.B_eq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have he : (fun S => Real.sqrt (P.p S)*P.val (Q.lead i) S) ⬝ᵥ
      (fun S => Real.sqrt (P.p S)*P.dev j.val S) = 0 := by
    refine Eq.trans ?_ (P.centered j.val (Q.lead i))
    refine sum_congr rfl fun S _ => ?_
    rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt (P.cert.nonneg S),mul_comm (P.val _ _)]
  rw [he,mul_zero,mul_zero]

end Prices
end RA18.Weight.Index
