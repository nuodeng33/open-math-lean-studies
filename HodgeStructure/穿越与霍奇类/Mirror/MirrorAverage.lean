import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]


variable {R : Type} [Ring R] [Algebra K R]

def avg (χ : G →* K) (r : G →* R) : R :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, χ g • r g

variable {χ : G →* K} {r : G →* R}

omit [CharZero K] in
theorem shift (sq : ∀ g, χ g * χ g = 1) (r : G →* R) (s : G) :
    r s * avg χ r = χ s • avg χ r := by
  unfold avg
  rw [mul_smul_comm,smul_comm (χ s),Finset.mul_sum]
  refine congrArg (fun u : R => (Fintype.card G : K)⁻¹ • u) ?_
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun g => ?_)
  simp only [show (Equiv.mulLeft s) g = s*g from rfl,map_mul,mul_smul_comm,smul_smul,←mul_assoc,sq,one_mul]

theorem avg_idempotent (sq : ∀ g, χ g * χ g = 1) (r : G →* R) :
    IsIdempotentElem (avg χ r) := by
  change avg χ r * avg χ r = avg χ r
  conv => lhs; lhs; unfold avg
  rw [smul_mul_assoc,Finset.sum_mul]
  simp only [smul_mul_assoc,shift sq,smul_smul,sq,one_smul,
    Finset.sum_const,Finset.card_univ]
  rw [←Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]


def algebraElement (χ : G →* K) (a : G →* M) : MonoidAlgebra K M :=
  avg χ ((MonoidAlgebra.of K M).comp a)

theorem input (sq : ∀ g, χ g * χ g = 1) (a : G →* M) :
    IsIdempotentElem (algebraElement χ a) :=
  avg_idempotent sq _

theorem endomorphismInterface {Q : MonoidAlgebra K M → Prop}
    (h : ∀ p, IsIdempotentElem p → Q p) (sq : ∀ g, χ g * χ g = 1) (a : G →* M) :
    Q (algebraElement χ a) :=
  h _ (input sq a)

end ProjectSign
