module

public import LogRank.TwiceBase

/-! A unit positive vector suffices for a two-slot measurement, also after damping. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset Jet Matrix Square Compression
open scoped Classical

variable {Z X : Type} [Fintype Z] {d : ℕ} {z : X → Z → ℝ} {x : X} {ε : ℝ}

theorem one_probe {q : Key Z d → ℝ} (he : 0 < ε)
    (h : ∀ H : Op Z d, Moment.Contractive H → (∀ i, H.col i ∈ positive z x) →
      en (Square.read H q 2) ≤ ε^2 * (1 + Angle.mass H))
    {v : Key Z d → ℝ} (hv : v ∈ positive z x) (hn : en v ≤ 1) :
    |q ⬝ᵥ mix v v| ≤ 2 * ε := by
  let H : Matrix (Key Z d) Unit ℝ := Matrix.of fun a _ => v a
  have hc : Moment.Contractive H := by
    intro w
    have hw : H *ᵥ w = w () • v := by
      funext a
      simp [H, mulVec, dotProduct, mul_comm]
    rw [Moment.test, hw, ← en, Square.en_factor]
    simpa only [dotProduct, Fintype.sum_unique, sq, mul_one] using
      mul_le_mul_of_nonneg_left hn (sq_nonneg (w ()))
  obtain ⟨G, hg, hm, hp, hr⟩ := NilTest.square_probe (z := z) (x := x) H hc (fun _ => hv)
  have hq := h G hg hp
  rw [← hr, hm, Square.mass_cols, Fintype.sum_unique, en_sum, Fintype.sum_unique] at hq
  have hr' : Square.read H q 2 default = q ⬝ᵥ mix v v := by
    simp only [Square.read, mixChain, mix_one]
    rfl
  rw [hr'] at hq
  change _ ≤ ε^2 * (1 + en v) at hq
  apply abs_le_of_sq_le_sq _ (by positivity)
  exact hq.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hn 1) (sq_nonneg ε)).trans
    (by nlinarith [sq_nonneg ε]))

theorem damped_probe {θ L R : ℝ} {p : Key Z d → ℝ} (he : 0 < ε) (hr : 1 ≤ R)
    (h : ∀ H : Op Z d, Moment.Contractive H → (∀ i, H.col i ∈ positive z x) →
      en (Square.read H (NilTest.residue L θ p) 2) ≤ ε^2 * (1 + Angle.mass H))
    {v : Key Z d → ℝ} (hv : v ∈ positive (R • z) x) (hn : en v ≤ 1) :
    |NilTest.quad (-θ) (dilate (L*R)⁻¹ p) ⬝ᵥ mix v v| ≤ 2 * ε := by
  obtain ⟨hs, hz⟩ := (mem_positive _ _).mp hv
  have hw : damp Z d R *ᵥ v ∈ positive z x :=
    (mem_positive _ _).mpr
      ⟨damp_space z x (zero_lt_one.trans_le hr).ne' hs, (damp_empty R v).trans hz⟩
  have hd : damp Z d R *ᵥ (damp Z d L *ᵥ p) = dilate (L*R)⁻¹ p := by
    funext i
    simp only [damp_apply, dilate, inv_pow, mul_pow, mul_inv]
    ring
  have hq := one_probe he h hw ((damp_contractive Z d hr v).trans hn)
  rw [← damp_mix, Compression.adjoint, damp_symm, NilTest.residue, NilTest.quad,
    mulVec_add, mulVec_smul, Rounds.scale_concat, hd] at hq
  exact hq

end LogRank.PairTest
