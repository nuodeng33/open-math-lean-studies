module

public import MeanPair.Binomial
public import MeanPair.Inverses

/-! MEAN-PAIR. All three functions equal the stated formal Laurent coefficients on the full monic slice. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {u : PS}

lemma root_difference (hm : Top 16 M) (hu : IsRoot M u) :
    PowerSeries.X^9 ∣ u-reverseAt 8 (octic M) ∧ PowerSeries.coeff 9 u = resB M := by
  obtain ⟨hs,hd⟩ := octic_spec hm
  let v := reverseAt 8 (octic M)
  have hv : PowerSeries.constantCoeff v = 1 := reverse_top hs
  have h₁ : reverseAt 16 (M-octic M^2) = (u-v)*(u+v) := by
    rw [reverse_sub,←hu.2,sq (octic M),reverse_mul hs.cap hs.cap]
    unfold v
    ring
  have h₂ : PowerSeries.X^9 ∣ reverseAt 16 (M-octic M^2) :=
    reverse_dvd (Nat.add_le_add_right hd 9)
  have h₃ : PowerSeries.constantCoeff (u+v) = 2 := by
    rw [map_add,hu.1,hv];norm_num
  have hu' := PowerSeries.mul_inv_cancel (u+v) (by rw [h₃];norm_num)
  have he : u-v = reverseAt 16 (M-octic M^2) * (u+v)⁻¹ := by
    rw [h₁,mul_assoc,hu',mul_one]
  refine ⟨he.symm ▸ (dvd_mul_of_dvd_left h₂ (u+v)⁻¹),?_⟩
  have e := congrArg (PowerSeries.coeff 9) he
  have h₀ : PowerSeries.coeff 9 v = 0 := reverse_after hs.cap (by decide)
  rw [map_sub,h₀,sub_zero,coeff_initial h₂,PowerSeries.constantCoeff_inv,h₃,
    reverse_coeff (by decide : 9 ≤ 16)] at e
  exact e.trans (div_eq_mul_inv _ _).symm

theorem residue_BC (hm : Top 16 M) (hd : Top 12 D) (hu : IsRoot M u) :
    PowerSeries.coeff 9 u = resB M ∧
    PowerSeries.coeff 5 (reverseAt 12 D * u⁻¹) = resC M D := by
  obtain ⟨he,hb⟩ := root_difference hm hu
  have hs := (octic_spec hm).1
  exact ⟨hb,(small_error he hu.1 (reverse_top hs) _).trans
    (quotient_series hd hs (by decide))⟩

theorem formal_residues (hm : Top 16 M) (hd : Top 12 D) :
    ∃! u : PS, IsRoot M u ∧
      PowerSeries.coeff 5 (reverseAt 16 M * (reverseAt 12 D)⁻¹) = resR M D ∧
      PowerSeries.coeff 9 u = resB M ∧
      PowerSeries.coeff 5 (reverseAt 12 D * u⁻¹) = resC M D := by
  obtain ⟨v,hv⟩ := exists_root hm
  exact ⟨v,⟨hv,residue_R hm hd,residue_BC hm hd hv⟩,fun _ ht => ht.1.unique hv⟩

end
end MultiplicationBudget.MeanPair
