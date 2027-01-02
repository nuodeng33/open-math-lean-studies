module

public import LogRank.MicaEnergy

/-! An upper bound and an exact lower increment for each homogeneous sector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

theorem energy_nn (ha : A.PosSemidef) (x : Tape I n → ℝ) : 0 ≤ energy A x :=
  dot_nonneg (factor_pos ha n) x

theorem energy_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (B-A).PosSemidef) (x : Tape I n → ℝ) : energy A x ≤ energy B x :=
  dot_mono (factor_mono ha hb h n) x

theorem energy_cap (ha : A.PosSemidef) (hc : 0 ≤ c)
    (hh : (c • (1 : Matrix I I ℝ) - A).PosSemidef) (x : Tape I n → ℝ) :
    energy A x ≤ c^n * en x := by
  have he : factor (c • (1 : Matrix I I ℝ)) n = c^n • (1 : Matrix (Tape I n) (Tape I n) ℝ) := by
    have hI : c • (1 : Matrix I I ℝ) = diagonal (fun _ => c) := by
      ext i j
      by_cases h : i=j <;> simp [h]
    rw [hI,diagonal_factor]
    ext i j
    by_cases h : i=j <;> simp [h]
  apply (energy_mono ha (PosSemidef.one.smul hc) hh x).trans_eq
  rw [energy,he,smul_mulVec,one_mulVec,dotProduct_smul]
  rfl

theorem increment (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : 0 ≤ c) (hs : (B-A-c • vecMulVec v v).PosSemidef)
    {x : Tape I (n+1) → ℝ} (hx : Sym x) :
    energy A x + c * (((n:ℝ)+1)*energy A (marked v x)) ≤ energy B x := by
  have hp : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  have h := dot_nonneg (inserted ha hb hp hc hs (n+1)) x
  rw [sub_mulVec,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,mark_energy _ _ hx] at h
  unfold energy at *
  linarith only [h]

end LogRank.Mica
