module

public import LogRank.LiftPacked

/-! Transport a full quadratic with an arbitrary linear correction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

variable [Fintype Z]

theorem raw_cancel (hρ : ρ ≠ 0) (a : ℝ) (f : Key Z d → ℝ) (x : Z → ℝ) :
    Jet.eval (ρ • x) ⬝ᵥ raw ρ⁻¹ a f = Jet.eval x ⬝ᵥ (a • f) := by
  refine sum_congr rfl fun w _ => ?_
  rw [eval_scaled,raw,dilate,inv_pow]
  rw [mul_assoc, mul_left_comm, mul_inv_cancel_left₀ (pow_ne_zero _ hρ)]

theorem raw_damped (hL : 1 ≤ L) (R a : ℝ) (f : Key Z d → ℝ) :
    damp Z d L *ᵥ raw (L*R) a f = raw R a f := by
  funext w
  simp only [damp_apply,raw,dilate,mul_pow,mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ (zero_lt_one.trans_le hL).ne')]

omit [Fintype Z] in
theorem raw_zero {f : Key Z d → ℝ} (hf : f (empty Z d) = 0) (R a : ℝ) :
    raw R a f (empty Z d) = 0 := by
  rw [raw,dilate,Pi.smul_apply,hf,smul_zero,mul_zero]

def quad (c : ℝ) (u : Key Z d → ℝ) := concat u u + c • u

theorem quad_eval {u : Key Z d → ℝ} (hu : DegreeLE u s) (hd : s+s ≤ d) (c : ℝ) (x : Z → ℝ) :
    Jet.eval x ⬝ᵥ quad c u = (Jet.eval x ⬝ᵥ u)^2 + c*(Jet.eval x ⬝ᵥ u) := by
  rw [quad,dotProduct_add,concat_eval _ hu hu hd,dotProduct_smul,smul_eq_mul,sq]

variable [Fintype I] [DecidableEq I] (P : Packed I b d s)

theorem Packed.at_node (hρ : ρ ≠ 0) (a τ : ℝ) (x : Finset I) :
    Jet.eval (lifted I b ρ τ x) ⬝ᵥ raw ρ⁻¹ a (P.image τ) =
      a * ∏ i : I, nodes I τ x i := by
  rw [lifted,raw_cancel hρ,dotProduct_smul,smul_eq_mul,P.node]

theorem Packed.quad_sums (hρ : ρ ≠ 0) (a c τ : ℝ)
    (ht : t ≤ s) (x : Fin t → I → ℝ) :
    Jet.eval (∑ i, ρ • liftPoint b (x i)) ⬝ᵥ quad c (raw ρ⁻¹ a (P.image τ)) =
      Jet.eval (∑ i, x i) ⬝ᵥ quad c (a • P.base τ) := by
  have hg : DegreeLE (a • P.base τ) (Fintype.card I) :=
    fun w hw => by rw [Pi.smul_apply,P.fit.2.1 τ w hw,smul_zero]
  rw [quad_eval (raw_degree (P.deg τ) _ _) P.length,quad_eval hg P.size,
    ← Finset.smul_sum,raw_cancel hρ,dotProduct_smul,dotProduct_smul,P.sums τ t ht x]

end LogRank.NilTest
