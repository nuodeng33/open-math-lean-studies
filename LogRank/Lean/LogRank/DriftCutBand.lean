module

public import LogRank.CanopySplitCut
public import LogRank.PrismLiftCut
public import LogRank.JetRankPreimage

/-! A common left projection for a matrix family, charged at the exact spectral threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DriftCut

open Finset Matrix Jet Moment CanopySplit
open scoped Classical
variable {I H Y : Type} [Fintype I] [Fintype H] {δ : ℝ} {r₀ : ℕ}

theorem above (T : Matrix I H ℝ) (hδ : 0 < δ) :
    ∃ P : Matrix H H ℝ, Pᵀ = P ∧ P * P = P ∧ Contractive P ∧
      (P.rank:ℝ) ≤ Angle.mass T / δ ∧
      ∀ v, test T (v - P *ᵥ v) ≤ δ * (v ⬝ᵥ v) := by
  let W := StatePick.see (HalveFlow.gram_psd T)
  let f := fun i => high δ (W.d i)
  let g := fun i => 1 - f i
  have hid : band W f * band W f = band W f := by
    apply band_square
    intro i
    unfold f high
    split <;> simp
  refine ⟨band W f, band_symm W f, hid, band_short W f (fun _ => high_short _ _), ?_, ?_⟩
  · have he : (band W f).trace = Angle.mass (band W f) := by
      rw [Angle.mass,band_symm,hid]
    rw [← OrthogonalBound.trace _ hid,he,band_mass,← eig_sum W,Finset.sum_div]
    exact sum_le_sum fun i _ => high_charge hδ (W.nn i)
  have hsum : band W f + band W g = 1 := by
    have hh := band_sum W f g (fun _ => 0) (fun _ => by unfold g; ring)
    simpa only [band,BinaryGrowth.rebuild,diagonal_zero,Matrix.mul_zero,Matrix.zero_mul,
      add_zero] using hh
  intro v
  have he : v - band W f *ᵥ v = band W g *ᵥ v := by
    rw [sub_eq_iff_eq_add,← add_mulVec,add_comm,hsum,one_mulVec]
  rw [he,band_gram,← HalveFlow.coord_norm W v,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : δ < W.d i
  · simpa only [g,f,high,ite_eq_left hi,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
      using mul_nonneg hδ.le (sq_nonneg ((W.Oᵀ *ᵥ v) i))
  rw [mul_comm δ]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa [g,f,high,hi] using (le_of_not_gt hi)

theorem projection (A : Y → Matrix H I ℝ) (hδ : 0 < δ)
    (ha : ∀ i, Angle.mass (A i) ≤ 1) (hr : listRank (fun i => flat (A i)) ≤ r₀) :
    ∃ P : Matrix H H ℝ, Pᵀ = P ∧ P * P = P ∧ Contractive P ∧
      (P.rank:ℝ) ≤ (r₀:ℝ) / δ ∧
      ∀ i v, test (A i)ᵀ (v - P *ᵥ v) ≤ δ * (v ⬝ᵥ v) := by
  obtain ⟨T,hm,hu⟩ := PrismLift.aggregate (fun i => (A i)ᵀ)
  obtain ⟨P,hp,hi,hc,hd,ht⟩ := above Tᵀ hδ
  refine ⟨P,hp,hi,hc,hd.trans (div_le_div_of_nonneg_right ?_ hδ.le),?_⟩
  · rw [Angle.mass_trans,hm]
    exact_mod_cast (listRank_transpose A).trans hr
  intro i v
  refine (hu i ?_ _).trans (ht v)
  rw [flat_mass,Angle.mass_trans]
  exact ha i

end LogRank.DriftCut
