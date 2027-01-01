module

public import LogRank.SieveCut
public import LogRank.Aim

/-! Sampling an entire subspace, normalized by the square root of the dimension budget. -/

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

def basisTarget {V : LogRank.Angle.Functions H} (P : LogRank.Angle.Frame V) (t a : ℕ) :=
  ((t:ℝ)^a)⁻¹ • P.op

theorem basisTarget_cost {V : LogRank.Angle.Functions H} (P : LogRank.Angle.Frame V)
    (hd : finrank ℝ V ≤ t^(2*a)) (ht : 0 < t) :
    LogRank.Angle.mass (basisTarget P t a) ≤ 1 := by
  have h : (finrank ℝ V:ℝ) ≤ (t:ℝ)^(2*a) := by exact_mod_cast hd
  rw [basisTarget,adv_mass_smul,dim_frame_mass,inv_pow,← pow_mul,mul_comm a 2,
    inv_mul_le_iff₀ (by positivity),mul_one]
  exact h

theorem basisTarget_cover {V : LogRank.Angle.Functions H} (P : LogRank.Angle.Frame V)
    (ht : 0 < t) (a : ℕ) {v : H → ℝ} (hu : v ⬝ᵥ v = 1) (hv : v ∈ V) :
    Covered (basisTarget P t a) t a v := by
  refine ⟨hu,(t:ℝ)^a • v,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hu,
      mul_one,← sq,← pow_mul,mul_comm a 2]
  · rw [basisTarget,smul_mulVec,mulVec_smul,P.fix hv,inv_smul_smul₀ (by positivity)]

theorem basisTarget_rank {V : Y → LogRank.Angle.Functions H}
    (P : ∀ i, LogRank.Angle.Frame (V i))
    {W : LogRank.Angle.Functions H} (hW : ∀ i, V i ≤ W) :
    colRank (fun i => basisTarget (P i) t a) ≤ finrank ℝ W := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact hW i (Submodule.smul_mem _ _ ((P i).member j))

theorem Escape.control {V : LogRank.Angle.Functions H} {P : LogRank.Angle.Frame V}
    {B : Matrix H L ℝ} (h : Escape (basisTarget P t a) B t d a)
    (ht : 0 < t) (hb : LinearMap.range B.mulVecLin ≤ V) :
    opLE B ((t^d:ℕ):ℝ)⁻¹ := by
  by_contra hh
  let p := principalOf hh
  have ht' : 0 < ((t^d:ℕ):ℝ)⁻¹ := by positivity
  have hp := p.unit_v ht'
  have hv : p.v ∈ V := Submodule.smul_mem _ _ (hb ⟨p.w,rfl⟩)
  have ha : Aim.level B p.v ≤ max ((t^d:ℕ):ℝ)⁻¹ (p.level/2) :=
    Aim.Good.level_le (h _ (basisTarget_cover P ht a hp hv)) (ht'.le.trans p.large.le) p.upper
  have hl : p.level = Aim.level B p.v := by
    have hx : Bᵀ *ᵥ p.v = p.level • p.w := by
      have hx := p.adjoint ht'
      rw [Principal.B,transpose_smul,smul_mulVec] at hx
      exact (inv_smul_eq_iff₀ (ht'.trans p.large).ne').mp hx
    rw [Aim.level,test,hx,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      p.unit,mul_one,← sq,sqrt_sq (ht'.le.trans p.large.le)]
  rw [← hl] at ha
  exact (max_lt p.large (half_lt_self (ht'.trans p.large))).not_ge ha

end LogRank.Sieve
