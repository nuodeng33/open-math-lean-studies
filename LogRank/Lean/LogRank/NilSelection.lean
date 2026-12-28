module

public import LogRank.NilSignal

/-! One strictly positive real scale works for all tested orders and all admissible probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable [Fintype Z] {n : ℕ} {L R a ε : ℝ} {f : ℝ → Key Z d → ℝ}

variable [DecidableEq Z]

theorem choose_scale (hn : 0 < n) (hd : n+n ≤ d) (he : 0 < ε)
    (hf : PathFit d n univ f) (hp : reduce s (ordinary (f 0)) ^ 2 = 0)
    (R : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ R*τ ≤ 1 ∧ |-(a*τ^n)| ≤ ε ∧ en (f τ) ≤ en (f 0) + 1 ∧
      ∀ t ≤ s, ∀ H : Op Z d, Moment.Contractive H →
        (∀ i, H.col i ∈ positive (nodes Z τ) ∅) →
        en (Square.read H (equation a n f τ) t) < ε^2 := by
  have h₁ := every_order (equation_cont a n hf.1) (equation_initial a hn hd (hf.2.1 0) hp) he
  have h₂ : ∀ᶠ τ : ℝ in 𝓝 0, R*τ < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show R*0 < 1 by simp))
  have ha' : Continuous (fun τ : ℝ => |-(a*τ^n)|) :=
    (continuous_const.mul (continuous_id.pow n)).neg.abs
  have h₃ : ∀ᶠ τ : ℝ in 𝓝 0, |-(a*τ^n)| < ε :=
    ha'.continuousAt.eventually (gt_mem_nhds (by simpa [zero_pow hn.ne'] using he))
  have h₄ : ∀ᶠ τ : ℝ in 𝓝 0, en (f τ) < en (f 0)+1 :=
    (cont_en hf.1).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have h₅ := (h₁.and (h₂.and (h₃.and h₄))).filter_mono (nhdsWithin_le_nhds
    (s := Set.Ioi (0:ℝ)))
  have h₆ : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ,hτ,h₁,h₂,h₃,h₄⟩ := (h₆.and h₅).exists
  exact ⟨τ,hτ,h₂.le,h₃.le,h₄.le,h₁⟩

theorem vertex_value (hf : PathFit d n univ f) (a τ : ℝ) (x : Finset Z) :
    Jet.eval (nodes Z τ x - nodes Z τ ∅) ⬝ᵥ (a • f τ) = a * ∏ i : Z, nodes Z τ x i := by
  have hx (i : Z) : nodes Z τ x i ^ 2 = τ * nodes Z τ x i := by
    rcases nodes_choice τ x i with h|h <;> rw [h] <;> ring
  rw [nodes_empty,sub_zero,dotProduct_smul,smul_eq_mul,hf.2.2.2 τ _ hx]

theorem cube_value (τ : ℝ) (x : Finset Z) :
    (∏ i : Z, nodes Z τ x i) = if x = univ then τ^Fintype.card Z else 0 := by
  split
  · rename_i h
    simp [h]
  rename_i h
  have he : ∃ i, i ∉ x := by
    by_contra! hall
    exact h (eq_univ_of_forall hall)
  obtain ⟨i,hi⟩ := he
  exact prod_eq_zero (mem_univ i) (nodes_of_notMem hi)

end LogRank.NilTest
