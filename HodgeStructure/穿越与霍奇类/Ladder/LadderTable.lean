import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import LadderFold

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}
variable {t : ℚ} {E : Type*} [AddCommGroup E] [Module ℚ E]
open Finset

def good (k t : ℚ) (L : E →ₗ[ℚ] E) (X P Z : ℕ → E) :=
  L (X 0) = Z 0 + t • P 0 ∧
  (∀ i < 256, L (X (i+1)) =
    Z (i+1) + t • P (i+1) + (k*d (i+1)) • P i) ∧ P 256 = 0

theorem aStep (L : E →ₗ[ℚ] E) (X P : ℕ → E)
    (h : good k t L X P 0) (hk : k ≠ 0) (ht : t ≠ 0) :
    L (total 257 (a r m k t) X) = total 257 (y m k t) P := by
  rw [foldRows _ (y m k t) L X P 0 h.1 h.2.1 h.2.2 (gradientA hk ht)]
  simp [total]

theorem uStep (L : E →ₗ[ℚ] E) (X P : ℕ → E)
    (h : good k t L X P 0) (hk : k ≠ 0) (ht : t ≠ 0) :
    L (total 257 (u r m k t) X) = (-(2+s k t)) • total 257 (y m k t) P := by
  rw [foldRows _ (fun i => -(2+s k t)*y m k t i) L X P 0 h.1 h.2.1 h.2.2
    (gradientU hk ht)]
  simp only [total,Pi.zero_apply,smul_zero,sum_const_zero,zero_add,Finset.smul_sum,
     smul_smul]

theorem yStep (L : E →ₗ[ℚ] E) (X W V : ℕ → E) (g : ℚ)
    (h : good k t L W V (fun i => (g*k*weight i) • X i)) (hk : k ≠ 0) :
    L (total 257 (y m k t) W) = g • (total 257 (u r m k t) X -
      s k t • total 257 (a r m k t) X) := by
  rw [foldRows (y m k t) (fun _ => 0) L W V (fun i => (g*k*weight i) • X i) h.1 h.2.1 h.2.2 (gradientY hk)]
  simp only [total,zero_smul,sum_const_zero,add_zero,Finset.smul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [u,b]
  module

theorem allSlots (L : E →ₗ[ℚ] E) (X P W V : ℕ → E) (g : ℚ)
    (h : good k t L X P 0)
    (h' : good k t L W V (fun i => (g*k*weight i) • X i))
    (hk : k ≠ 0) (ht : t ≠ 0) :
    L (total 257 (a r m k t) X) = total 257 (y m k t) P ∧
    L (total 257 (y m k t) W) = g • (total 257 (u r m k t) X -
      s k t • total 257 (a r m k t) X) ∧
    L (total 257 (u r m k t) X) = (-(2+s k t)) • total 257 (y m k t) P :=
  ⟨aStep L X P h hk ht,yStep L X W V g h' hk,uStep L X P h hk ht⟩

end SlopeOrders
