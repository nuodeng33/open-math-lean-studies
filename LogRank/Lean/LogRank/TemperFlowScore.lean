module

public import LogRank.TemperFlowTrim
public import LogRank.JetAdvCost

/-! A two-sided projection changes the score by controlled marginal losses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TemperFlow

open Finset Matrix Moment Graft
open scoped Classical
variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype Y]
  {m : ℕ} {Q : Matrix Z (H × L) ℝ} {P : Matrix H H ℝ} {R : Matrix L L ℝ}
  {S : Y → Matrix H (Fin m) ℝ} {T : Y → Matrix L (Fin m) ℝ}

theorem keep_mass {k : ℝ} (hp : Trim k S P) (i : Y) :
    Angle.mass (keep P S i) ≤ Angle.mass (S i) :=
  Jet.adv_mass_left hp.rest _

private theorem product (hQ : Contractive Q) (A : Matrix H (Fin m) ℝ)
    (B : Matrix L (Fin m) ℝ) :
    test Q (flat (A * Bᵀ)) ≤ Angle.mass A * Angle.mass B := by
  apply (hQ _).trans
  rw [flat_mass,Angle.mass_sum,Angle.mass_sum,Angle.mass_sum,Finset.sum_mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simpa only [Matrix.mul_apply,transpose_apply,dotProduct,sq] using Angle.cs (A i) (B j)

private theorem split (Q : Matrix Z (H × L) ℝ) (A B : Matrix H L ℝ) :
    test Q (flat (A+B)) ≤ 2 * (test Q (flat A) + test Q (flat B)) := by
  have he : flat (A+B) = flat A + flat B := rfl
  rw [he,test,mulVec_add]
  exact Compression.en_add _ _

private theorem single (hQ : Contractive Q) (hP : Contractive (1-P))
    (A : Matrix H (Fin m) ℝ) (B : Matrix L (Fin m) ℝ)
    (hA : Angle.mass A ≤ 1) (hB : Angle.mass B ≤ 1) :
    test Q (flat (A * Bᵀ)) ≤ 2*(2*(test Q (flat (((1-P)*A) * ((1-R)*B)ᵀ)) +
      Angle.mass (R*B)) + Angle.mass (P*A)) := by
  let U := (1-P)*A
  have hu : Angle.mass U ≤ 1 := (Jet.adv_mass_left hP A).trans hA
  have he : U * Bᵀ + P*A * Bᵀ = A * Bᵀ := by
    rw [← Matrix.add_mul,show U + P*A = A by
      rw [show U = A-P*A by rw [show U = (1-P)*A by rfl,Matrix.sub_mul,Matrix.one_mul],
        sub_add_cancel]]
  have hf : U * ((1-R)*B)ᵀ + U * (R*B)ᵀ = U * Bᵀ := by
    rw [← Matrix.mul_add,← transpose_add,Matrix.sub_mul,Matrix.one_mul,sub_add_cancel]
  have h₁ := split Q (U * Bᵀ) (P*A * Bᵀ)
  have h₂ := split Q (U * ((1-R)*B)ᵀ) (U * (R*B)ᵀ)
  rw [he] at h₁
  rw [hf] at h₂
  have hp := (product hQ (P*A) B).trans (mul_le_of_le_one_right (Angle.mass_nn _) hB)
  have hr := (product hQ U (R*B)).trans (mul_le_of_le_one_left (Angle.mass_nn _) hu)
  exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (h₂.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) (by norm_num))) hp) (by norm_num))

theorem score_bound [Nonempty Y] (hQ : Contractive Q) (hP : Contractive (1-P))
    (hS : ∀ i, Angle.mass (S i) ≤ 1) (hT : ∀ i, Angle.mass (T i) ≤ 1) :
    Score Q S T ≤ 2*(2*(Score Q (keep P S) (keep R T) + loss R T) + loss P S) := by
  have h := avg_mono (U := univ) fun i _ =>
    avg_mono (U := univ) fun j _ => single (R := R) hQ hP (S i) (T j) (hS i) (hT j)
  simpa only [Score,keep,loss,avg_mul,avg_add,avg_const univ_nonempty] using h

end LogRank.TemperFlow
