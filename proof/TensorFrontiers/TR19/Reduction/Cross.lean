module

public import TensorFrontiers.TR19.Reduction.Gain
public import TensorFrontiers.TR19.Reduction.Line

/-! Applying the odd trace bound to the other input proves a transition law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction


def score (M : Fin a → Family k p) (x : V a) (v : V k) :=
  gain (vecSq x) (∑ i, x i • M i) v

theorem exchange (M : Fin a → Family k p) (x : V a) (v : V k) :
    combine (∑ i, x i • M i) v = combine (fun i => combine (M i) v) x := by
  simp only [combine, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (fun c : ℝ => c • M i j) (mul_comm _ _)

theorem reverse_score (M : Fin a → Family k p) (x : V a) (v : V k) :
    score M x v = gain (vecSq v) (fun i => combine (M i) v) x := by
  rw [score,gain,gain,exchange]
  ring

theorem score_quad (M : Fin a → Family k p) (v : V k) :
    Quadratic (fun x => score M x v) := by
  simp_rw [reverse_score]
  exact gain_quad _ _

theorem root_mul {Q : V a → V k → ℝ} (hq : ∀ v, Quadratic (fun x => Q x v))
    {x : V a} {v : V k} (hr : root Q x v) (t : ℝ) :
    root Q (t • x) (t • v) := by
  constructor
  · rw [vecSq_smul,vecSq_smul,hr.1]
  intro y
  have h := (hq y).smul t x
  rw [smul_dotProduct,smul_eq_mul,mul_pow,← hr.2]
  exact h

variable {M : Fin a → Family k p}

theorem roots (hk : 0 < k) (hp : Odd p)
    (h : ∀ x, vecSq x = 1 → Tight (∑ i, x i • M i)) (x : V a) :
    ∃ z, root (score M) x z := by
  by_cases hx : x = 0
  · subst x
    refine ⟨0,by simp [vecSq],fun v => ?_⟩
    have hh := (score_quad M v).zero
    simpa using hh
  obtain ⟨r,u,_,hu,rfl⟩ := unit_scale x hx
  obtain ⟨z,hz,he⟩ := (h u hu).axis hk hp
  refine ⟨r • z,root_mul (score_quad M) ?_ r⟩
  exact ⟨hz.trans hu.symm, fun v => by rw [score,hu,he]⟩

/-- A fixed full direction z in the second input forces a full direction
in the first input. The reversed energy allowance is already exhausted. -/
theorem transition (hk : 0 < k) (hp : Odd p)
    (h : ∀ x, vecSq x = 1 → Tight (∑ i, x i • M i)) :
    Transition (score M) := by
  intro x z hz y
  let B : Family a p := fun i => combine (M i) z
  have hc : Controls B (vecSq z) := by
    intro u hu
    have hb := control_all (h u hu).1 z
    rw [exchange,one_mul] at hb
    exact hb
  have he (t : V a) : score M t z = gain (vecSq z) B t := reverse_score M t z
  have hn (t : V a) : 0 ≤ gain (vecSq z) B t := by
    obtain ⟨w,hw⟩ := roots hk hp h t
    rw [← he, hw.2]
    exact sq_nonneg _
  have hs : gain (vecSq z) B x = vecSq z * vecSq z := by
    rw [← he, hz.2, dot_self, pow_two]
  rw [he]
  exact gain_rank hp hc hn hz.1.symm hs y

end Reduction

end TensorFrontiers.TR19
