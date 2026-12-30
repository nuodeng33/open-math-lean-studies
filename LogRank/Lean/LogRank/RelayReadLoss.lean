module

public import LogRank.SlotMixFamily
public import LogRank.SlotEntropyBound

/-! For a single orthonormal basis, replacing every conditional square root by
one fixed root makes the centered matrix vanish. The pairwise loss controls
the cost of this replacement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RelayRead

open Finset Matrix Angle PairLaw SlotEntropy SlotMix SlotVariance
open scoped Classical Kronecker

variable {D I U : Type} [Fintype D] [Nonempty D] [Fintype I]
  {a : Unit → D → D → ℝ} {T : D → Matrix I I ℝ}

theorem root_close (ht : ∀ i, (T i).PosSemidef) (hm : ∀ i, mass (T i) = 1) :
    0 ≤ SlotEntropy.loss T ∧ ∃ R : Matrix I I ℝ, mean (fun i => mass (T i - R)) ≤ 2 * SlotEntropy.loss T := by
  let g (j : D) := mean (fun i => mass (T i - T j))
  have he : mean g = 2 * SlotEntropy.loss T := by
    unfold g SlotEntropy.loss
    rw [PairLaw.swap]
    simp only [mass_diff, hm, fun i => Angle.sym (ht i), PairLaw.diff, PairLaw.const,
      PairLaw.times]
    ring
  have hn : 0 ≤ mean g := PairLaw.nn_of fun _ => PairLaw.nn_of fun _ => mass_nn _
  obtain ⟨j,_,hj⟩ := exists_min_image univ g univ_nonempty
  have hb : g j ≤ mean g := (PairLaw.const (X := D) (g j)).symm.trans_le
    (PairLaw.mono fun i => hj i (mem_univ _))
  exact ⟨by linarith only [he,hn],T j,hb.trans_eq he⟩

private theorem centered_mean (ha : Family a) (i j : D) :
    mean (fun z => centered a z i j) = 0 := by
  let A := Matrix.of (a ())
  have hr : A * Aᵀ = 1 := by
    ext k l
    rw [Matrix.one_apply]
    exact ha.basis () k l
  have hc : Aᵀ * A = 1 := mul_eq_one_comm.mp hr
  have hs : (∑ k, a () k i * a () k j) = (1 : Matrix D D ℝ) i j :=
    congrArg (fun M : Matrix D D ℝ => M i j) hc
  rw [mean_prod]
  have hf (p : Unit) : mean (fun k => SlotVariance.centered a (p,k) i j) = 0 := by
    cases p
    simp only [SlotVariance.centered, Matrix.sub_apply, vecMulVec_apply, PairLaw.diff,
      PairLaw.const, Matrix.smul_apply, smul_eq_mul]
    rw [PairLaw.as_sum, hs, div_eq_inv_mul, sub_self]
  simp only [hf, PairLaw.const]

omit [Fintype I] in
private theorem constant_zero (ha : Family a) (B : Matrix I I ℝ) :
    meanMat (fun z => centered a z ⊗ₖ B) = 0 := by
  ext i j
  simp only [meanMat, Matrix.of_apply, Matrix.kroneckerMap_apply, PairLaw.times',
    centered_mean ha, zero_mul, Matrix.zero_apply]

variable [Fintype U] {P : Matrix U I ℝ} {e : D → U → U}

theorem one_basis (ha : Family a) (ht : ∀ i, (T i).PosSemidef) (hm : ∀ i, mass (T i) = 1)
    (he : ∀ i, T i * T i = density (P.submatrix (e i) id)) (hs : SlotEntropy.loss T ≤ 1/32768) :
    deviation (rowsAt a U) (samples P (fun z => e z.2)) ≤ 1/4 := by
  obtain ⟨R,hr⟩ := (root_close ht hm).2
  have h : mean (fun z : Unit × D => mass (T z.2 - R)) ≤ 1/16384 := by
    simp only [mean_prod, PairLaw.const]
    linarith only [hr,hs]
  have hb := SlotPerturb.bound a (fun z => T z.2) (fun _ => R) ha.unit (fun z => hm z.2) h
  rw [constant_zero ha, sub_zero] at hb
  rw [deviation_eq _ _ _ (W := fun z => T z.2) (fun z => ht z.2) (fun z => he z.2)]
  exact hb.trans (by norm_num)

end LogRank.RelayRead
