module

public import LogRank.VineyardWhiten

/-! A positive inverse square root for the covariance of a finite subpopulation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyWash

open Finset Real Matrix Compression Moment
open scoped Classical
variable {H J X Y : Type} [Fintype H] [Fintype J]
    {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {y : Y → H → ℝ}
    {A : Matrix J H ℝ} {P B : Matrix H H ℝ} {c δ t : ℝ}

structure Whitening (U : Finset X) (x : X → H → ℝ) (t : ℝ)
    (P B : Matrix H H ℝ) : Prop where
  pos : P.PosSemidef
  forward : ∀ u v, (P *ᵥ u) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ v
  right : ∀ v, en (B *ᵥ v) = en v + t * avg U (fun i => (x i ⬝ᵥ v)^2)
  left : ∀ v, en v = en (P *ᵥ v) + t * avg U (fun i => ((P *ᵥ x i) ⬝ᵥ v)^2)

theorem exists_whitening (U : Finset X) (x : X → H → ℝ) (ht : 0 < t) :
    ∃ P B, Whitening U x t P B := by
  let C := (1 : Matrix H H ℝ) + t • Moment.covariance x U
  have hp : C.PosDef :=
    PosDef.one.add_posSemidef ((Moment.covariance_psd x U).smul ht.le)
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
  have hP : P.PosSemidef := by
    simpa only [hl,Matrix.one_mul,he] using Angle.sandwich hR P
  have hright (v : H → ℝ) :
      en (R *ᵥ v) = en v + t * avg U (fun i => (x i ⬝ᵥ v)^2) := by
    have hm : en (R *ᵥ v) = v ⬝ᵥ C *ᵥ v := by
      rw [← hs,← mulVec_mulVec,adjoint,Angle.sym hR]
      rfl
    rw [hm,show C = 1 + t • covariance x U from rfl,
      add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
      smul_eq_mul,covariance_test]
    simp only [en,dotProduct_comm v]
  refine ⟨P,R,hP,?_,hright,?_⟩
  · intro u v
    rw [← he,← adjoint,mulVec_mulVec,hl,one_mulVec]
  intro v
  simpa only [mulVec_mulVec,hh,one_mulVec,adjoint P,he] using hright (P *ᵥ v)

end LogRank.CanopyWash
