module

public import LogRank.LogCore

/-! Apply the cutoff at the bit length of the original rank. The
retained probabilities are positive on their own finite domains. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

variable {e : ℝ}

theorem choose_core (p : X → ℝ) (hp : Law p) (h : ∀ x, 0 < p x)
    (hs : avg (fun i => p i^2) ≤ Real.exp (5/2)) (hr : 1 ≤ (R:ℝ)*e) (he : 0 < e)
    (hh : 2*e ≤ 1) :
    ∃ S : Finset X, S.Nonempty ∧ ∃ a,
      Retained (Subtype.val : ↥S → X) a p (e/128) ∧
        ∀ i : ↥S, |Real.log (p i.val)| ≤ (height R:ℝ)+12 := by
  obtain ⟨S,ht,hS⟩ := log_core p hp h hs ((height R:ℝ)+12)
  have hd : 1-weight p S ≤ e/128 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos ((height R:ℝ)+12))
    apply hS.trans
    have hz := mul_le_mul_of_nonneg_right (rank_cutoff R) he.le
    linarith only [hz,mul_le_mul_of_nonneg_right hr
      (by positivity : 0 ≤ 1+Real.exp (5/2))]
  have hm : 1/2 ≤ weight p S := by linarith only [hh,hd]
  obtain ⟨a,ha⟩ := retain_set hp h S hm hd
  refine ⟨S,?_,a,ha,fun i => ht i.val i.property⟩
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at hm
  norm_num [weight] at hm

theorem row_near {m : ℝ} {x : X} (ho : Opt (gain f b e H) p q)
    (h : 2 * (div p+div q) ≤ 5) (he : 0 < e)
    (hx : |Real.log (p x)| ≤ m) (hh : 1024*(m+3) ≤ (H:ℝ)) :
    |field (bad f b) q x - expectation (bad f b) p q| ≤ e/128 := by
  have hm := (abs_nonneg _).trans hx
  have ht : 0 < (H:ℝ) := by linarith only [hm,hh]
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht,ho.row_identity he x,
    abs_mul,abs_of_pos (show 0 < 8*e by positivity)]
  have hu : |div p - Real.log (p x)| ≤ m+3 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith only [h₂,ho.left.div_nonneg],
      by linarith only [h₁,h,ho.right.div_nonneg]⟩
  linarith only [mul_le_mul_of_nonneg_left hu he.le,mul_le_mul_of_nonneg_right hh he.le]

omit [Fintype X] [Nonempty X] [Nonempty Y] [Nonempty J] in
theorem Retained.field_change {d : ℝ} (ty : Retained r c q d)
    (f : X → Y → Bool) (b : Bool) (x : X) :
    |field (fun i j => bad f b i (r j)) c x - field (bad f b) q x| ≤ d := by
  apply ty.close (bad f b x)
  intro y
  rw [bad,SparsePhase.entry]
  split <;> constructor <;> norm_num

end LogRank.Signal
