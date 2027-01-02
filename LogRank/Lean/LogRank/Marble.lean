module

public import LogRank.MarblePaid

/-! Numerical estimate for the actual continuously discounted two-clock observer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Marble

open Real Finset Square.Fast.Brook
open scoped Classical
variable {K d h j N : ℕ} {J ρ ε δ b κ₀ κ₁ T t u : ℝ}

theorem observer_sharp (hK : 0 < K) (hJ : J = 1000 * log (K:ℝ))
    (hJ' : 10000000 ≤ J) (hh : (h:ℝ) ≤ J/10000000)
    (hd : log ((d:ℝ)+1) ≤ J/10000000)
    (hε : 0 ≤ ε) (hε' : ε ≤ exp (-10*J))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ exp (-2*J))
    (hρ : 0 ≤ 1-ρ) (hρ' : 1-ρ ≤ exp (-(96/1000)*J))
    (hb : 0 < b) (hb' : b ≤ 1) (h₀ : 0 < κ₀) (h₀' : κ₀ ≤ 1)
    (h₁ : κ₁ = exp (-(1/5)*J)) (hj : (16:ℝ)^j ≤ 16 * exp (3*J))
    (hT : 4*J ≤ bandTime (N+1)) (ht : 0 ≤ t) (ht' : t ≤ 3/2*J) :
    Kelvin.discount (φ J) t * Virga.observer K d h j N ρ ε δ b κ₀ κ₁ t ≤
      exp (-(2095/1000)*J) := by
  have x : Window K d h j N J ρ ε δ b κ₀ κ₁ t :=
    ⟨hK,hJ,hJ',hh,hd,⟨hε,hε'⟩,⟨hδ,hδ'⟩,⟨hρ,hρ'⟩,
      Cap.unit hb.le hb',Cap.unit h₀.le h₀',h₁,hj,hT,ht,ht'⟩
  exact x.discounted.bound

theorem observer (hK : 0 < K) (hJ : J = 1000 * log (K:ℝ))
    (hJ' : 10000000 ≤ J) (hh : (h:ℝ) ≤ J/10000000)
    (hd : log ((d:ℝ)+1) ≤ J/10000000)
    (hε : 0 ≤ ε) (hε' : ε ≤ exp (-10*J))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ exp (-2*J))
    (hρ : 0 ≤ 1-ρ) (hρ' : 1-ρ ≤ exp (-(96/1000)*J))
    (hb : 0 < b) (hb' : b ≤ 1) (h₀ : 0 < κ₀) (h₀' : κ₀ ≤ 1)
    (h₁ : κ₁ = exp (-(1/5)*J)) (hj : (16:ℝ)^j ≤ 16 * exp (3*J))
    (hT : 4*J ≤ bandTime (N+1)) (ht : 0 ≤ t) (ht' : t ≤ 3/2*J) :
    Kelvin.discount (φ J) t * Virga.observer K d h j N ρ ε δ b κ₀ κ₁ t ≤
      exp (-(209/100)*J) := by
  refine (observer_sharp hK hJ hJ' hh hd hε hε' hδ hδ' hρ hρ'
    hb hb' h₀ h₀' h₁ hj hT ht ht').trans ?_
  exact exp_le_exp.mpr (by linarith only [hJ'])

end LogRank.Marble
