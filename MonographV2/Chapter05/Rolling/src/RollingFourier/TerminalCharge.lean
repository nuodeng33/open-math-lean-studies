module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
noncomputable section

/-- Numerical charge in the accepted TerminalTests Ready condition.
Definition matches TerminalTests.charge exactly; the forthcoming bridge
uses that accepted theorem rather than proving the terminal tests again. -/
def terminalCharge (h n : ℕ) (ρ c : ℝ) :=
  (4:ℝ)^(h^2)*(n:ℝ)^(2*h^2)*ρ^(h^2-h)*c^(2*h^2)

/-- From the actual rolling atom saving n^-2·2^-3s and h≥log₂ n,
the terminal witness charge has exponent at most
(4+2C)h²-3s(h²-h), with c≤2^C a fixed comparison constant.
This is the exact algebra needed for SECOND-TERM §4. -/
theorem terminal_charge_exponent (h n : ℕ) (hn : 0 < n) (hh : 1 ≤ h)
    (s C ρ c : ℝ) (_hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (hnlog : (n:ℝ) ≤ (2:ℝ)^h)
    (hρ' : ρ ≤ ((n:ℝ)^2)⁻¹*(2:ℝ)^(-3*s))
    (hc' : c ≤ (2:ℝ)^C) :
    terminalCharge h n ρ c ≤
      (2:ℝ)^((4+2*C)*(h:ℝ)^2-3*s*((h:ℝ)^2-h)) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnat : h ≤ h^2 := by nlinarith
  have hcast : ((h^2-h:ℕ):ℝ) = (h:ℝ)^2-h := by
    rw [Nat.cast_sub hnat,Nat.cast_pow]
  unfold terminalCharge
  calc
    _ ≤ (4:ℝ)^(h^2)*(n:ℝ)^(2*h^2)*
        (((n:ℝ)^2)⁻¹*(2:ℝ)^(-3*s))^(h^2-h)*((2:ℝ)^C)^(2*h^2) := by
      gcongr
    _ = (4:ℝ)^(h^2)*(n:ℝ)^(2*h)*(2:ℝ)^((-3*s)*((h^2-h:ℕ):ℝ))*
        (2:ℝ)^(C*((2*h^2:ℕ):ℝ)) := by
      rw [mul_pow,inv_pow,← pow_mul,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      have hpow : (n:ℝ)^(2*h^2)*((n:ℝ)^(2*(h^2-h)))⁻¹ = (n:ℝ)^(2*h) := by
        rw [← pow_sub₀ (n:ℝ) hnR.ne' (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))]
        congr 1
        omega
      calc
        _ = (4:ℝ)^(h^2)*((n:ℝ)^(2*h^2)*((n:ℝ)^(2*(h^2-h)))⁻¹)*
          (2:ℝ)^((-3*s)*((h^2-h:ℕ):ℝ))*(2:ℝ)^(C*((2*h^2:ℕ):ℝ)) := by ring
        _ = _ := by rw [hpow]
    _ ≤ (4:ℝ)^(h^2)*((2:ℝ)^h)^(2*h)*(2:ℝ)^((-3*s)*((h^2-h:ℕ):ℝ))*
        (2:ℝ)^(C*((2*h^2:ℕ):ℝ)) := by gcongr
    _ = _ := by
      rw [← pow_mul]
      have h4 : (4:ℝ)^(h^2) = (2:ℝ)^((2:ℝ)*(h:ℝ)^2) := by
        rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,← pow_mul,← Real.rpow_natCast]
        push_cast
        ring_nf
      have h2 : (2:ℝ)^(h*(2*h)) = (2:ℝ)^((2:ℝ)*(h:ℝ)^2) := by
        rw [← Real.rpow_natCast]
        push_cast
        ring_nf
      rw [h4,h2,hcast,← Real.rpow_add (by norm_num : 0 < (2:ℝ)),
        ← Real.rpow_add (by norm_num : 0 < (2:ℝ)),← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
      push_cast
      ring_nf

/-- For h≥2 and s sufficiently large relative to the fixed comparison
constant C, the exponent above is at most -h². Consequently this
charge vanishes when h=ceil(log₂ n) grows. -/
theorem terminal_exponent_negative (h s C : ℝ) (hh : 2 ≤ h)
    (_hs : 0 ≤ s) (hlarge : 5+2*C ≤ 3*s/2) :
    (4+2*C)*h^2-3*s*(h^2-h) ≤ -h^2 := by
  have H : h^2/2 ≤ h^2-h := by nlinarith
  have hP := mul_le_mul_of_nonneg_left H (show 0 ≤ 3*s by positivity)
  have hQ := mul_le_mul_of_nonneg_right hlarge (sq_nonneg h)
  nlinarith

end
end MultiplicationBudget.RollingFourier
