import FourBoundaryLift
open Polynomial Filter Set
open scoped Topology
namespace MF01.FourBoundary

theorem epsilon_chart_lift (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (b : ℝ)
    (hbk : 0 < b*k 5) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let a := b/(8*ε)
      ∃ s t e F G : ℝ, 0 < e ∧
        actualAlpha j b a = -2*s*t ∧
        (actualR k b a).coeff 6 = -2*e*F ∧
        (actualR k b a).coeff 5 = -2*e*G ∧
        actualZ j k b a = actualAlpha j b a*e^2-2*F*G := by
  have hb : b ≠ 0 := by intro h; rw [h,zero_mul] at hbk; exact (lt_irrefl _ hbk)
  have hk : k 5 ≠ 0 := by intro h; rw [h,mul_zero] at hbk; exact (lt_irrefl _ hbk)
  have hl : Tendsto (fun ε : ℝ => 8*ε/b) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => 8*ε/b) := by fun_prop
    have h : Tendsto (fun ε : ℝ => 8*ε/b) (𝓝 0) (𝓝 (8*0/b)) := hc.continuousAt
    simpa using h.mono_left nhdsWithin_le_nhds
  have hEv := hl (normalized_eventual_sign j k b hk)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hEv,hpos] with ε hE hε
  dsimp
  have hden : 0 < 8*ε := by positivity
  have ha : b/(8*ε) ≠ 0 := div_ne_zero hb hden.ne'
  have hinv : (b/(8*ε))⁻¹ = 8*ε/b := inv_div _ _
  have hak : 0 < b/(8*ε)*k 5 := by
    rw [div_mul_eq_mul_div]
    positivity
  apply actual_positive_root _ _ _ _ hb ha hak
  · rw [hinv]; exact hE.1
  · rw [hinv]; exact hE.2

#print axioms epsilon_chart_lift
end MF01.FourBoundary
