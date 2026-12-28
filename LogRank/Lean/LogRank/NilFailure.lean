module

public import LogRank.NilSelection

/-! Exact two-valued fits admitting uniformly small measurements but no comparably cheap refit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable [Fintype Z] {n : ℕ} {L R a ε : ℝ} {f : ℝ → Key Z d → ℝ}

variable [DecidableEq Z] {C : ℝ}

def ShortWatch (z : Finset Z → Z → ℝ) (p : Key Z d → ℝ) (s : ℕ) (ε : ℝ) : Prop :=
  ∀ t ≤ s, ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ positive z ∅) → en (Square.read H p t) < ε^2

structure Failure (s k : ℕ) (C τ L R a ε : ℝ) (p : Key Z d → ℝ) : Prop where
  scale : 0 < τ
  small : R*τ ≤ 1
  signal : 0 < a
  offset : |-(a*τ^Fintype.card Z)| ≤ ε
  accuracy : 0 < ε
  price : ε ≤ 1
  left : 2*(k:ℝ) ≤ L
  left_tail : (2*(k:ℝ)/L)^k ≤ ε
  right : 1 ≤ R
  right_tail : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2
  degree : DegreeLE p (Fintype.card Z)
  at_zero : p (empty Z d) = 0
  norm : en p ≤ 1
  values : ∀ x : Finset Z, Jet.eval (nodes Z τ x - nodes Z τ ∅) ⬝ᵥ (damp Z d L *ᵥ p) =
    a * ∏ i : Z, nodes Z τ x i
  test : let u := damp Z d L *ᵥ p
         ShortWatch (nodes Z τ) (concat u u + (-(a*τ^Fintype.card Z)) • u) s ε
  expensive : ∀ g : Key Z (d+d) → ℝ, (∀ x : Finset Z,
    Jet.eval (R • (nodes Z τ x - nodes Z τ ∅)) ⬝ᵥ g =
    Jet.eval (nodes Z τ x - nodes Z τ ∅) ⬝ᵥ (damp Z d L *ᵥ p)) → C*ε < en g^2

theorem expensive {τ : ℝ} (ht : 0 < τ) (hr : 1 ≤ R) (hb : R*τ ≤ 1)
    (h : (R^Fintype.card Z)^4 * (Fintype.card (Key Z (d+d)):ℝ)^2 * (C*ε) < a^4)
    (g : Key Z (d+d) → ℝ) (hg : ∀ x : Finset Z,
    Jet.eval (R • (nodes Z τ x - nodes Z τ ∅)) ⬝ᵥ g = a * ∏ i : Z, nodes Z τ x i) :
    C * ε < en g^2 := by
  have h₁ := cube_lower ht (zero_lt_one.trans_le hr) hb g hg
  have h₂ := pow_le_pow_left₀ (sq_nonneg a) h₁ 2
  rw [← pow_mul, mul_pow, mul_pow, ← pow_mul] at h₂
  by_contra! hh
  exact h.not_ge (h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

theorem failure_at (hZ : Fintype.card Z = 2^j) (h : 8*2^j < k) (hd : 2*k ≤ d)
    (hc : 0 < C) :
    ∃ (τ L R a ε : ℝ) (p : Key Z d → ℝ), Failure (j+1) k C τ L R a ε p := by
  have hz : 8*Fintype.card Z < k := by omega
  have hn : 0 < Fintype.card Z := hZ.symm ▸ Nat.two_pow_pos j
  obtain ⟨f,hf,hp⟩ := generate_path j 2 (by decide) (univ : Finset Z)
    (by rw [card_univ,hZ]) (d := d) (by omega)
  rw [← hZ] at hf
  rw [show j+2-1 = j+1 by omega] at hp
  have hu : 1 ≤ en (f 0)+1 := le_add_of_nonneg_left (en_nn _)
  let N := (Fintype.card (Key Z (d+d)):ℝ)
  obtain ⟨L,R,a,ε,hL,hk,hR,ha,he,he',hleft,hright,hraw,hprice⟩ :=
    scales (d := d) hz hu (show 0 ≤ N by unfold N; positivity) hc
  obtain ⟨τ,ht,hb,hθ,hf',htests⟩ := choose_scale (a := a) hn (by omega) he hf hp R
  refine ⟨τ,L,R,a,ε,raw L a (f τ),ht,hb,ha,hθ,he,he',hk,hleft,hR,hright,
    raw_degree (hf.2.1 τ) _ _,?_,?_,?_,?_,?_⟩
  · rw [raw,dilate,Pi.smul_apply,hf.2.2.1 τ,smul_zero,mul_zero]
  · exact (raw_bound hL a (hf.2.1 τ)).trans
      ((mul_le_mul_of_nonneg_left hf' (sq_nonneg _)).trans hraw)
  · intro x
    rw [raw_value hL]
    exact vertex_value hf a τ x
  · dsimp only
    rw [raw_value hL]
    exact htests
  intro g hg
  apply expensive ht hR hb hprice g
  intro x
  rw [hg,raw_value hL]
  exact vertex_value hf a τ x

end LogRank.NilTest
