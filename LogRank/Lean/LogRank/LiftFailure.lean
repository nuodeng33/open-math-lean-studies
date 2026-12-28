module

public import LogRank.LiftPick
public import LogRank.LiftScales
public import LogRank.LiftCube

/-! A refitting obstruction for any tested length s with 6s ≤ k. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

variable {X : Type} [Fintype Z] {C : ℝ}

structure Miss (s k : ℕ) (C a L R ε : ℝ) (z : X → Z → ℝ) (x : X)
    (p : Key Z d → ℝ) : Prop where
  signal : 0 < a
  offset : a ≤ ε
  price : ε ≤ 1
  left : 2*(k:ℝ) ≤ L
  left_tail : (2*(k:ℝ)/L)^k ≤ ε
  right : 1 ≤ R
  right_tail : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2
  degree : DegreeLE p s
  at_zero : p (empty Z d) = 0
  norm : en p ≤ 1
  test : ∀ t ≤ s, ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ positive z x) →
    en (Square.read H (quad (-a) (damp Z d L *ᵥ p)) t) < ε^2
  expensive : ∀ g : Key Z (d+d) → ℝ, (∀ i,
    Jet.eval (R • (z i - z x)) ⬝ᵥ g =
    Jet.eval (z i - z x) ⬝ᵥ (damp Z d L *ᵥ p)) → C*ε < en g^2

variable [Fintype I] [DecidableEq I] [Nonempty I]

theorem linear_failure (P : Packed I b d s) (hk : 6*s ≤ k) (hc : 0 < C) :
    ∃ (τ L R a ε : ℝ) (p : Key (Key I b) d → ℝ), 0 < τ ∧
      Miss s k C a L R ε (lifted I b R⁻¹ τ) ∅ p ∧
      ∀ x : Finset I, Jet.eval (lifted I b R⁻¹ τ x - lifted I b R⁻¹ τ ∅)
          ⬝ᵥ (damp _ d L *ᵥ p) = if x = univ then a else 0 := by
  let N := (Fintype.card (Key (Key I b) (d+d)):ℝ)
  have hu : 1 ≤ en (P.image 0) + 1 := le_add_of_nonneg_left (en_nn _)
  obtain ⟨L,R,a,ε,hL,hl,hR,ha,he,he',htail,hs,hraw,hprice⟩ :=
    linear_scales (d := d) P.slots hk hu (show 0 ≤ N by unfold N; positivity) hc

  have hr : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  have hcont : Continuous (fun τ : ℝ => -(a*τ^Fintype.card I)) :=
    (continuous_const.mul (continuous_id.pow _)).neg
  obtain ⟨τ,ht,ht',h₀,h₁,hw⟩ :=
    P.pick (inv_ne_zero hr) a he hcont (by simp [zero_pow Fintype.card_pos.ne'])
  rw [inv_inv] at hw
  rw [abs_neg,abs_of_pos (by positivity)] at h₀
  let p := raw (L*R) a (P.image τ)
  let z := lifted I b R⁻¹ τ
  have hv (x : Finset I) : Jet.eval (z x - z ∅) ⬝ᵥ (damp _ d L *ᵥ p) =
      a * ∏ i : I, nodes I τ x i := by
    dsimp only [z,p]
    rw [lifted_zero,sub_zero,raw_damped hL]
    simpa only [inv_inv] using P.at_node (inv_ne_zero hr) a τ x
  refine ⟨τ,L,R,a*τ^Fintype.card I,ε,p,ht,?_,?_⟩
  · refine ⟨by positivity,h₀,he',hl,htail,hR,hs,raw_degree (P.deg τ) _ _,
      raw_zero (P.zero τ) _ _,?_,?_,?_⟩
    · exact (raw_bound (one_le_mul_of_one_le_of_one_le hL hR) a (P.deg τ)).trans
        ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans hraw)
    · dsimp only [p]
      rw [raw_damped hL]
      exact hw
    intro g hg
    apply lift_expensive ht ht' hprice g
    intro x
    have hv' := (hg x).trans (hv x)
    rw [lifted_zero,sub_zero,lifted,smul_inv_smul₀ hr] at hv'
    exact hv'
  intro x
  rw [hv,cube_value]
  split <;> simp

end LogRank.NilTest
