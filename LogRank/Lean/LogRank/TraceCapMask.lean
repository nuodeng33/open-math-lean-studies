module

public import LogRank.LinearRecovery

/-! Use one cutoff for length and another for the total letter weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.TraceCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {j d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

def missed (w : Z → ℕ) (W j : ℕ) (v : Key Z D → ℝ) (a : Key Z D) : ℝ :=
  if j < a.val.length ∨ W < wt w a then v a else 0

omit [Fintype Z] in
theorem central_low (hv : v ∈ broad w (2*W) z x) : central (low w W v) := by
  obtain ⟨u,hu,he⟩ := hv
  have hc : central u := by
    apply central_of_span
    apply Submodule.span_mono _ hu
    rintro _ ⟨i,rfl⟩
    exact ⟨z i-z x,rfl⟩
  intro A B h
  have hh : wt w A = wt w B := (h.map w).sum_eq
  rw [low,low,hh]
  split
  · next hB =>
    rw [he A (by omega),he B (by omega)]
    exact hc _ _ h
  rfl

theorem low_left (hv : Low w W f) (h : d ≤ D) :
    f ⬝ᵥ truncate h v = f ⬝ᵥ truncate h (low w W v) := by
  refine sum_congr rfl fun a _ => ?_
  rcases le_or_gt (wt w a) W with ha|ha
  · change f a * v (embed Z h a) = f a * low w W v (embed Z h a)
    rw [low_eq w W v (show wt w (embed Z h a) ≤ W from ha)]
  rw [hv _ ha,zero_mul,zero_mul]

omit [Fintype Z] in
theorem cutoff_diff (w : Z → ℕ) (W j : ℕ) (v : Key Z D → ℝ) :
    low w W v - above j (low w W v) = v - missed w W j v := by
  funext a
  rw [Pi.sub_apply,Pi.sub_apply,above,missed,low]
  split_ifs <;> simp <;> omega

theorem split_snapshot (hd : d ≤ D) (u v : Key Z D → ℝ) :
    snapshot hd (u-v) = snapshot hd u - snapshot hd v := by
  ext i j
  simp only [snapshot,submatrix_apply,Matrix.sub_apply,hankel,of_apply,Matrix.mulVec_sub,
    Pi.sub_apply]
  split <;> simp

end LogRank.Grade.TraceCap
