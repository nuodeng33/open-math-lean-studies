module

public import LogRank.GlideAimMass
public import LogRank.SieveCut

/-! Regularize matrix labels through their joint column span, independently of their widths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d a E f r t u k : ℕ}

open Sieve (Covered colRank charge cutScale)

variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
    {F : Y → Matrix H J ℝ} {G : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ}
    {Q : Matrix Z (H × L) ℝ} {U V T : Finset Y}

theorem list_le_card (v : Y → H → ℝ) : listRank v ≤ Fintype.card H := by
  simpa only [Matrix.one_mulVec] using listRank_generated (1 : Matrix H H ℝ) v

/-- The square of the joint column rank pays for the flattened list of factors. -/
theorem compress (F : Y → Matrix H J ℝ) :
    ∃ G : Y → Matrix H (Fin (colRank F)) ℝ,
      (∀ i, G i * (G i)ᵀ = F i * (F i)ᵀ) ∧
      listRank (fun i => flat (G i)) ≤ (colRank F)^2 := by
  obtain ⟨D,c,hc⟩ := listRank_factor (fun p : Y × J => (F p.1).col p.2)
  change Matrix H (Fin (colRank F)) ℝ at D
  let W (i : Y) : Matrix (Fin (colRank F)) J ℝ := Matrix.of fun l j => c (i,j) l
  have he (i : Y) : F i = D * W i := by
    ext l j
    exact congrFun (hc (i,j)) l
  have hps (i : Y) : (W i * (W i)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (W i)
  choose M hm heq using fun i => Angle.root_exists (hps i)
  refine ⟨fun i => D * M i,?_,(listRank_matrix D M).trans ?_⟩
  · intro i
    rw [he,transpose_mul,transpose_mul,Angle.sym (hm i),← Matrix.mul_assoc,
      Matrix.mul_assoc D,heq,← Matrix.mul_assoc D,Matrix.mul_assoc _ _ Dᵀ]
  simpa only [Fintype.card_prod,Fintype.card_fin,sq] using
    list_le_card (fun i => flat (M i))

theorem same_probe (h : ∀ i, G i * (G i)ᵀ = F i * (F i)ᵀ)
    (Q : Matrix Z (H × L) ℝ) (w : L → ℝ) (i : Y) :
    probe Q (G i) w = probe Q (F i) w := by
  rw [probe_mass,probe_mass,Angle.mass,Angle.mass,transpose_mul,transpose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (G i),h,← Matrix.mul_assoc _ (F i),
    Matrix.mul_assoc _ _ (sectionAt Q w)ᵀ]

end LogRank.GlideAim
