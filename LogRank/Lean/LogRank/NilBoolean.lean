module

public import LogRank.NilFailure

/-! A Boolean column, its exact vanishing equation and a later detectable order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable [Fintype Z] {n : ℕ} {L R a ε : ℝ} {f : ℝ → Key Z d → ℝ}

variable [DecidableEq Z] {C τ : ℝ} {p : Key Z d → ℝ}

def whole (x : Finset Z) (_ : Unit) : Bool := decide (x ≠ univ)

theorem Failure.sign [Nonempty Z] (h : Failure s k C τ L R a ε p) (x : Finset Z) :
    Jet.eval (nodes Z τ x - nodes Z τ ∅) ⬝ᵥ (damp Z d L *ᵥ p) =
      (a * τ^Fintype.card Z / 2) *
        (Paths.signed whole x () - Paths.signed whole (∅ : Finset Z) ()) := by
  have he : (∅ : Finset Z) ≠ univ := univ_nonempty.ne_empty.symm
  rw [h.values, cube_value]
  by_cases hx : x = univ
  · simp [Paths.signed,whole,hx,he]
    ring
  simp [Paths.signed,whole,hx,he]

theorem Failure.vanish (h : Failure s k C τ L R a ε p)
    (hd : Fintype.card Z + Fintype.card Z ≤ d) (x : Finset Z) :
    let u := damp Z d L *ᵥ p
    Jet.eval (nodes Z τ x - nodes Z τ ∅) ⬝ᵥ
      (concat u u + (-(a*τ^Fintype.card Z)) • u) = 0 := by
  have hg : DegreeLE (damp Z d L *ᵥ p) (Fintype.card Z) := by
    intro w hw
    rw [damp_apply,h.degree w hw,mul_zero]
  dsimp only
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, concat_eval _ hg hg hd, h.values,
    cube_value]
  split <;> ring

def fee (k d : ℕ) : ℝ :=
  (2 * (((2*k:ℕ):ℝ)+1))^(64*(2*k)) * ((d:ℝ)+1)

omit [DecidableEq Z] in
theorem detected {X : Type} {z : X → Z → ℝ} {x : X} {q : Key Z d → ℝ}
    (hs : ∀ t ≤ s, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive z x) → en (Square.read H q t) < ε^2)
    (h : ¬ MonitoredAll z x q k ε) :
    ∃ t, s < t ∧ t ≤ 2*k ∧ ∃ H : Op Z d, Moment.Contractive H ∧
      (∀ i, H.col i ∈ positive z x) ∧
      ε^2*(1+Angle.mass H) < en (Square.read H q t) := by
  unfold MonitoredAll at h
  push Not at h
  obtain ⟨t,_,ht,H,hH,hp,hl⟩ := h
  refine ⟨t,?_,ht,H,hH,hp,hl⟩
  by_contra! he
  apply (hs t he H hH hp).not_ge
  exact (le_mul_of_one_le_right (sq_nonneg ε) (le_add_of_nonneg_right
    (Angle.mass_nn H))).trans hl.le

theorem Failure.late (h : Failure s k (fee k d) τ L R a ε p) (hk : 1 ≤ k)
    (hd : 2*k ≤ d) :
    let u := damp Z d L *ᵥ p
    let q := concat u u + (-(a*τ^Fintype.card Z)) • u
    ∃ t, s < t ∧ t ≤ 2*k ∧ ∃ H : Op Z d, Moment.Contractive H ∧
      (∀ i, H.col i ∈ positive (nodes Z τ) ∅) ∧
      ε^2*(1+Angle.mass H) < en (Square.read H q t) := by
  apply detected h.test
  intro hw
  obtain ⟨g,_,hg,he⟩ := refit_deep_fast (nodes Z τ) ∅ hk hd h.norm h.at_zero
    h.left h.left_tail h.accuracy h.price R h.right h.right_tail _ h.offset hw
  exact (h.expensive g hg).not_ge he

end LogRank.NilTest
