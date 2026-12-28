module

public import LogRank.JetDamp
public import LogRank.JetProjection

/-! Scaling the letters and damping the words exactly cancel on evaluations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {X Z : Type} {d : ℕ} {c : ℝ}

private theorem scaled_product (c : ℝ) (z : Z → ℝ) (w : List Z) :
    (w.map (c • z)).prod = c^w.length * (w.map z).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,Pi.smul_apply,smul_eq_mul,ih,
      List.length_cons,pow_succ,List.map_cons,List.prod_cons]
    ring

theorem eval_scaled (c : ℝ) (z : Z → ℝ) (w : Key Z d) :
    eval (c • z) w = c^w.val.length * eval z w :=
  scaled_product c z w.val

variable [Fintype Z]

theorem damp_eval (hc : c ≠ 0) (z : Z → ℝ) (d : ℕ) :
    damp Z d c *ᵥ eval (c • z) = eval z := by
  funext w
  rw [damp_apply,eval_scaled,inv_mul_cancel_left₀ (pow_ne_zero _ hc)]

theorem damp_one (c : ℝ) (Z : Type) [Fintype Z] (d : ℕ) :
    damp Z d c *ᵥ one Z d = one Z d := by
  classical
  funext w
  rw [damp_apply]
  by_cases he : w = empty Z d
  · subst w
    simp [empty]
  simp [one, he]

theorem damp_space (z : X → Z → ℝ) (x : X) (hc : c ≠ 0)
    {v : Key Z d → ℝ} (hv : v ∈ space (c • z) x) :
    damp Z d c *ᵥ v ∈ space z x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    change damp Z d c *ᵥ eval (c • z i - c • z x) ∈ space z x
    rw [← smul_sub,damp_eval hc]
    exact eval_mem z x i
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [mulVec_add]
    exact Submodule.add_mem _ hu hv
  | smul a v _ hv =>
    rw [mulVec_smul]
    exact Submodule.smul_mem _ a hv

theorem damp_E (z : X → Z → ℝ) (x : X) (hc : c ≠ 0) :
    E z x * damp Z d c * E (c • z) x = damp Z d c * E (c • z) x := by
  apply mulVec_injective
  funext v
  simp only [← mulVec_mulVec]
  exact E_fix z x (damp_space z x hc (E_mem _ _ v))

end LogRank.Jet
