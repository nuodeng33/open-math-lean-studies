module

public import LogRank.JetReadBound

/-! Translation from a moving anchor preserves membership in the full evaluation span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable [Fintype Z]

theorem mix_zero (v : Key Z d → ℝ) : mix 0 v = 0 := by
  rw [mix,show tens 0 v = 0 by funext p; simp [tens],mulVec_zero]

theorem mix_zero' (v : Key Z d → ℝ) : mix v 0 = 0 := (mix_comm _ _).trans (mix_zero _)

theorem mix_add (v w u : Key Z d → ℝ) : mix (v+w) u = mix v u + mix w u := by
  have hh : tens (v+w) u = tens v u + tens w u := by
    funext p
    exact add_mul _ _ _
  rw [mix,hh,mulVec_add]
  rfl

theorem mix_add' (v w u : Key Z d → ℝ) : mix v (w+u) = mix v w + mix v u := by
  rw [mix_comm,mix_add,mix_comm w,mix_comm u]

theorem mix_sub (v w u : Key Z d → ℝ) : mix (v-w) u = mix v u - mix w u := by
  have hh : tens (v-w) u = tens v u - tens w u := by
    funext p
    exact sub_mul _ _ _
  rw [mix,hh,mulVec_sub]
  rfl

theorem mix_smul (a : ℝ) (v w : Key Z d → ℝ) : mix (a • v) w = a • mix v w := by
  have hh : tens (a • v) w = a • tens v w := by
    funext p
    exact mul_assoc _ _ _
  rw [mix,hh,mulVec_smul]
  rfl

theorem mix_smul' (a : ℝ) (v w : Key Z d → ℝ) : mix v (a • w) = a • mix v w := by
  rw [mix_comm,mix_smul,mix_comm]

variable {X : Type} (z : X → Z → ℝ) (x i : X)

theorem mix_eval (j : X) :
    mix (eval (d := d) (z j - z i)) (eval (z i - z x)) = eval (z j - z x) := by
  rw [mix,cut_eval,sub_add_sub_cancel]

theorem translate_mem {v : Key Z d → ℝ} (hv : v ∈ space z i) :
    mix v (eval (z i - z x)) ∈ space z x := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    rw [mix_eval]
    exact eval_mem _ _ _
  | zero => rw [mix_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    rw [mix_add]
    exact Submodule.add_mem _ hv hw
  | smul a v _ hv =>
    rw [mix_smul]
    exact Submodule.smul_mem _ a hv

end LogRank.Jet
