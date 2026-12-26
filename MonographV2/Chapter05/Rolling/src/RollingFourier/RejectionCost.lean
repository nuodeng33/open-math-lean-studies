module
public import RollingFourier.Factors

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- The original §5 rejection-price algebra before summation over
geometric scales. Write a=2^(-j/2), theta≥u^4*a*K/W, h≤C L u a².
The term from (3) then has coefficient C*C' j² a/u³ rather than
counting all rejected gates at their maximum cost. -/
theorem rejection_cost_one (j u a K W L theta R eps h C Cp err : ℝ)
    (_hj : 0 ≤ j) (hu : 0 < u) (ha : 0 < a) (hK : 0 < K)
    (hW : 0 < W) (hL : 0 < L) (htheta : 0 < theta)
    (hR : 0 ≤ R) (_heps : 0 ≤ eps) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hCp : 0 ≤ Cp) (_herr : 0 ≤ err)
    (ht : u^4*a*K/W ≤ theta)
    (hexp : h ≤ C*L*u*a^2)
    (hrej : eps ≤ Cp * (j^2*K/(theta*L*W))*R + err) :
    h*eps ≤ C*Cp*(j^2*a/u^3)*R + h*err := by
  have ht' : u^4*a*K ≤ theta*W := (div_le_iff₀ hW).1 ht
  have hden : 0 < theta*L*W := by positivity
  have hcoeff : C*L*u*a^2 * (Cp*(j^2*K/(theta*L*W))*R) ≤
      C*Cp*(j^2*a/u^3)*R := by
    calc
      _ = (C*Cp*j^2*u*a^2*K*R)/(theta*W) := by
        field_simp

      _ ≤ (C*Cp*j^2*u*a^2*K*R)/(u^4*a*K) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) ht'
      _ = _ := by field_simp
  calc
    h*eps ≤ h*(Cp*(j^2*K/(theta*L*W))*R+err) :=
      mul_le_mul_of_nonneg_left hrej hh
    _ = h*(Cp*(j^2*K/(theta*L*W))*R) + h*err := by ring
    _ ≤ C*Cp*(j^2*a/u^3)*R + h*err :=
      add_le_add_left ((mul_le_mul_of_nonneg_right hexp (by positivity)).trans hcoeff) _

end
end MultiplicationBudget.RollingFourier
