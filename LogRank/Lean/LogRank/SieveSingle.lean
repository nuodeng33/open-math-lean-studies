module

public import LogRank.SieveLower

/-! For a fixed column space the orthogonal projector attains the exact threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



open Module

omit [Fintype H] in
theorem identity_test {Q : Matrix Z (H × L) ℝ} {B : Matrix H L ℝ} {b : Z → ℝ}
    (he : flat B = Qᵀ *ᵥ b) (w : L → ℝ) :
    B *ᵥ w = (sectionAt Q w)ᵀ *ᵥ b := by
  funext i
  have hh (j : L) : B i j = ∑ z, Q z (i,j)*b z := congrFun he (i,j)
  simp only [mulVec,dotProduct,hh,sectionAt,transpose_apply,of_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem direct_test {B : Matrix H L ℝ} {b : Z → ℝ} {V : LogRank.Angle.Functions H}
    (P : LogRank.Angle.Frame V) (hs : LinearMap.range B.mulVecLin ≤ V)
    (hb : b ⬝ᵥ b ≤ 1) (he : flat B = Qᵀ *ᵥ b) (w : L → ℝ) :
    test B w ≤ probe Q P.op w := by
  have hx := test_mass ((sectionAt Q w * P.op)ᵀ) hb
  rw [LogRank.Angle.mass_trans,transpose_mul,P.trans,test,← mulVec_mulVec,
    ← identity_test he, P.fix (show B *ᵥ w ∈ V from hs ⟨w,rfl⟩)] at hx
  rw [probe_mass]
  exact hx

theorem uniform_test {τ W : ℝ} {n : ℕ} {V : LogRank.Angle.Functions H}
    (hn : 0 < n) (hv : finrank ℝ V ≤ n) (ht : 0 < τ) (hp : 0 < W)
    (hw : (n:ℝ) ≤ W * τ^2) :
    ∃ R : Matrix H H ℝ, LogRank.Angle.mass R ≤ 1 ∧
      ∀ (L Z : Type) [Fintype L] [Fintype Z],
      ∀ (Q : Matrix Z (H × L) ℝ) (B : Matrix H L ℝ) (b : Z → ℝ),
      LinearMap.range B.mulVecLin ≤ V → b ⬝ᵥ b ≤ 1 → flat B = Qᵀ *ᵥ b →
      (∀ w, w ⬝ᵥ w = 1 → probe Q R w ≤ W⁻¹) → opLE B τ := by
  obtain ⟨P⟩ := LogRank.Angle.frameOfSpace V
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨(√(n:ℝ))⁻¹ • P.op,?_,?_⟩
  · rw [adv_mass_smul,dim_frame_mass,inv_pow,sq_sqrt hn'.le,inv_mul_le_iff₀ hn',mul_one]
    exact_mod_cast hv
  intro L Z _ _ Q B b hV hb he hq
  by_contra hh
  let p := principalOf hh
  have h₁ := hq p.w p.unit
  rw [probe_mass,Matrix.mul_smul,adv_mass_smul,inv_pow,sq_sqrt hn'.le,
    inv_mul_le_iff₀ hn',← probe_mass] at h₁
  have h₂ := (direct_test P hV hb he p.w).trans h₁
  rw [test_cov,p.eigen,dotProduct_smul,smul_eq_mul,p.unit,mul_one,← div_eq_mul_inv] at h₂
  have h₃ := (div_le_iff₀ hp).mpr (hw.trans_eq (mul_comm W _))
  exact (pow_lt_pow_left₀ p.large ht.le (by decide : 2 ≠ 0)).not_ge (h₂.trans h₃)

end LogRank.Sieve
