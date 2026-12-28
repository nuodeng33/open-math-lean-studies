module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
noncomputable section

/-- Leading constants in the actual §3 rejection estimate after dividing
by W. From conditional trial means and the ordinary-cost bound, the
candidate count ≥theta L K/(1600 j²) (half-floor allowance included)
gives the original coefficient j² K/(theta L Wold), not the number
of sampled gates. -/
theorem rejection_estimate_explicit (Z W Wold α C K L theta j Gp R δ : ℝ)
    (hW : 0 < W) (hWold : 0 < Wold) (hC : 0 ≤ C)
    (hK : 0 < K) (hL : 0 < L) (hθ : 0 < theta) (hj : 0 < j)
    (hGp : 0 < Gp) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hsize : K ≤ Wold)
    (hα : α = 2*W/Gp)
    (hcand : theta*L*K/(1600*j^2) ≤ Gp)
    (hcount : Z ≤ C*α/Wold*(2*K^2*(R+δ)+Gp*K/L^2)+W/L^3) :
    Z/W ≤ (6400*C*j^2*K)/(theta*L*Wold)*(R+δ) + 2*C/L^2 + 1/L^3 := by
  have H := (div_le_div_of_nonneg_right hcount hW.le)
  rw [hα] at H
  have hsplit :
      (C*(2*W/Gp)/Wold*(2*K^2*(R+δ)+Gp*K/L^2)+W/L^3)/W =
        4*C*K^2/(Gp*Wold)*(R+δ)+2*C*K/(Wold*L^2)+1/L^3 := by
    field_simp
   ; ring
  rw [hsplit] at H
  refine H.trans ?_
  have hc1 : 4*C*K^2/(Gp*Wold) ≤ 6400*C*j^2*K/(theta*L*Wold) := by
    calc
      _ ≤ 4*C*K^2/((theta*L*K/(1600*j^2))*Wold) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hcand hWold.le)
      _ = _ := by field_simp; ring
  have hc2 : 2*C*K/(Wold*L^2) ≤ 2*C/L^2 := by
    calc
      _ = (2*C/L^2)*(K/Wold) := by ring
      _ ≤ (2*C/L^2)*1 := mul_le_mul_of_nonneg_left ((div_le_one hWold).2 hsize) (by positivity)
      _ = _ := mul_one _
  have hc1' := mul_le_mul_of_nonneg_right hc1 (add_nonneg hR hδ)
  linarith

end
end MultiplicationBudget.RollingFourier
