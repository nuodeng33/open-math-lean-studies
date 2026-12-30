module

public import LogRank.SampleCovariance
public import LogRank.MatrixShrink

/-! Whitening a finite real representation while preserving its linear readings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype I]

private theorem whiten_pair (u : X → I → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ P R : Matrix I I ℝ, Pᵀ = P ∧ P * R = 1 ∧ R * P = 1 ∧
      ∀ v, en (R *ᵥ v) = en v + r * Moment.avg univ (fun x => (u x ⬝ᵥ v)^2) := by
  let C := (1 : Matrix I I ℝ) + r • Moment.covariance u univ
  have hp : C.PosDef :=
    PosDef.one.add_posSemidef ((Moment.covariance_psd u univ).smul hr.le)
  obtain ⟨R, hR, hs⟩ := Angle.root_exists hp.posSemidef
  have hd : IsUnit R.det := by
    have h := hp.det_pos
    rw [← hs, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h.ne')
  let P := R⁻¹
  have hl : P * R = 1 := Matrix.nonsing_inv_mul _ hd
  have hh : R * P = 1 := Matrix.mul_nonsing_inv _ hd
  have ht : Pᵀ * R = 1 := by
    simpa only [transpose_mul, Angle.sym hR, transpose_one] using congrArg Matrix.transpose hh
  have he : Pᵀ = P := by
    calc
      Pᵀ = Pᵀ * (R * P) := by rw [hh, Matrix.mul_one]
      _ = P := by rw [← Matrix.mul_assoc, ht, Matrix.one_mul]
  refine ⟨P, R, he, hl, hh, fun v => ?_⟩
  have hm : en (R *ᵥ v) = v ⬝ᵥ C *ᵥ v := by
    rw [← hs, ← mulVec_mulVec, adjoint, Angle.sym hR]
    rfl
  rw [hm, show C = 1 + r • Moment.covariance u univ from rfl,
    add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Moment.covariance_test]
  simp only [en, dotProduct_comm v]

theorem whiten (u : X → I → ℝ) (b : Y → I → ℝ) {r : ℝ} (hr : 0 < r)
    (hb : ∀ y, en (b y) ≤ r) (ht : ∀ x y, |u x ⬝ᵥ b y| ≤ 1) :
    ∃ (P : Matrix I I ℝ) (c : Y → I → ℝ), Pᵀ = P ∧ (∀ v, en (P *ᵥ v) ≤ en v) ∧
      (∀ y, en (c y) ≤ 2*r) ∧ (∀ x y, (P *ᵥ u x) ⬝ᵥ c y = u x ⬝ᵥ b y) ∧
      ∀ v, r * (∑ x, ((P *ᵥ u x) ⬝ᵥ v)^2) ≤ (Fintype.card X : ℝ)*en v := by
  obtain ⟨P, R, hp, hl, hh, he⟩ := whiten_pair u hr
  have hi (v : I → ℝ) :
      en v = en (P *ᵥ v) + r * Moment.avg univ (fun x => (u x ⬝ᵥ P *ᵥ v)^2) := by
    simpa only [mulVec_mulVec, hh, one_mulVec] using he (P *ᵥ v)
  refine ⟨P, fun y => R *ᵥ b y, hp, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (le_add_of_nonneg_right (mul_nonneg hr.le
      (Moment.avg_nonneg fun x _ => sq_nonneg _))).trans_eq (hi v).symm
  · intro y
    have ha : Moment.avg univ (fun x => (u x ⬝ᵥ b y)^2) ≤ 1 := by
      rcases isEmpty_or_nonempty X with h | h
      · simp [Moment.avg]
      apply Moment.avg_le univ_nonempty
      intro x _
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ht x y) 2
    rw [he, two_mul]
    exact add_le_add (hb y) ((mul_le_mul_of_nonneg_left ha hr.le).trans_eq (mul_one r))
  · intro x y
    rw [← hp, ← adjoint, mulVec_mulVec, hl, one_mulVec]
  intro v
  rcases isEmpty_or_nonempty X with h | h
  · simp
  have ha : r * Moment.avg univ (fun x => (u x ⬝ᵥ P *ᵥ v)^2) ≤ en v :=
    (le_add_of_nonneg_left (en_nn _)).trans_eq (hi v).symm
  have hm := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (Fintype.card X))
  rw [mul_left_comm, ← card_univ, Moment.avg_times univ_nonempty, card_univ] at hm
  simpa only [adjoint P, hp] using hm

end LogRank.Vineyard
