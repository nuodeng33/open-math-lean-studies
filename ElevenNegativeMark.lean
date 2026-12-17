module

public import EulerPhysical
public import RhoResult
public import CompressionUniqueness
public import SeparatedEleven

@[expose] public section

/-! The physical eleven-site negative mark of IE28 §3 is identified end
to end, using the true branch, its global uniqueness and exact algebra. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

theorem eleven_physical_negative_mark (C : SeparatedOrdinary 11) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ d : Fin 11 → ℝ,
      (∀ i, 0 < d i) ∧
      (diagonal d * physicalK (compressedNodes C.x δ)).charpoly = (X-1)^11 ∧
      (∑ i, ((physicalShifted (compressedNodes C.x δ) d)^10 *ᵥ d) i) < 0 ∧
      ∀ p : Fin 11 → ℝ, (∀ i, 0 < p i) →
        (diagonal p * physicalK (compressedNodes C.x δ)).charpoly = (X-1)^11 → p = d := by
  let ρ : ℝ := (Nat.factorial 11 : ℝ) ^ ((11 : ℝ)⁻¹)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hR : ρ^11 = (Nat.factorial 11 : ℝ) := by
    exact Real.rpow_inv_natCast_pow (n := 11) (by positivity) (by decide)
  let p := Rho.Data.G ρ
  have hp : p 0 = 1 := Rho.Data.G_first ρ
  have hP (j : Fin 10) : plusCoefficient (shiftedCollision p) (j.val+1) =
      (Nat.choose 11 (j.val+1) : ℝ)*ρ^(j.val+1) := by
    have hC := Rho.Data.exact_coalescent_spectrum ρ hR
    have hI : (ρ • (1 : Matrix (Fin 11) (Fin 11) ℝ)).charpoly = (X-Polynomial.C ρ)^11 := by
      have H : ρ • (1 : Matrix (Fin 11) (Fin 11) ℝ) = diagonal (fun _ : Fin 11 => ρ) := by
        ext i j : 1
        by_cases h : i=j <;> simp [Matrix.smul_apply,h]
      rw [H,Matrix.charpoly_diagonal]
      simp
    rw [← hI] at hC
    rw [plusCoefficient_eq_of_charpoly hC,plusCoefficient_scale,plusCoefficient_of_one,mul_comm]
  obtain ⟨d,hd,hL⟩ := exact_physical_compressed_mark_limit (n := 10) (by decide)
    C.x p C.increasing.injective ρ hρ hR hp hP
  have hNeg := hL.eventually (eventually_lt_nhds (Rho.Data.exact_coalescent_negative_mark ρ hρ hR))
  filter_upwards [hd,hNeg,physical_compression_exists_unique C] with δ ⟨hD,hC⟩ hN hU
  obtain ⟨w,hw,hW⟩ := hU
  exact ⟨d δ,hD,hC,hN,fun p hp hp' => (hW p ⟨hp,hp'⟩).trans (hW _ ⟨hD,hC⟩).symm⟩

#print axioms IE28.eleven_physical_negative_mark

end
end IE28
