module

public import LogRank.RelativeSignal

/-! A linear payoff minus a relative entropy has an explicit
unique maximizer, with no appeal to differentiability at zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset
variable {X : Type} [Fintype X] [Nonempty X] {p u : X → ℝ}

def normExp (L : X → ℝ) := avg (fun x => Real.exp (L x/4))

def gibbs (L : X → ℝ) (x : X) := Real.exp (L x/4)/normExp L

theorem exp_pos (L : X → ℝ) : 0 < normExp L :=
  div_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty) (by positivity)

theorem gibbs_pos (L : X → ℝ) (x : X) : 0 < gibbs L x :=
  div_pos (Real.exp_pos _) (exp_pos _)

theorem gibbs_law (L : X → ℝ) : Law (gibbs L) := by
  refine ⟨fun x => (gibbs_pos _ _).le,?_⟩
  unfold gibbs
  rw [← sum_div,div_eq_iff (exp_pos _).ne']
  exact (mul_div_cancel₀ _ (by positivity : (Fintype.card X:ℝ) ≠ 0)).symm

def priceAt (L u : X → ℝ) := avg (fun x => u x * L x) - 4*div u

theorem priceAt_eq (L : X → ℝ) (hu : Law u) :
    priceAt L u = 4*Real.log (normExp L) - 4*relative u (gibbs L) := by
  have hm : (∑ x, u x * Real.log (gibbs L x)) =
      (∑ x, u x*L x)/4 - Fintype.card X*Real.log (normExp L) := by
    simp only [gibbs,Real.log_div (Real.exp_pos _).ne' (exp_pos _).ne',Real.log_exp,
      mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,← sum_mul,hu.total]
  unfold priceAt relative avg
  rw [hm]
  field_simp
  ring

theorem gibbs_unique (L : X → ℝ) (hp : Law p)
    (h : ∀ u, Law u → priceAt L u ≤ priceAt L p) : p = gibbs L := by
  by_contra ht
  have hx := h _ (gibbs_law L)
  rw [priceAt_eq L (gibbs_law _),relative_self,priceAt_eq L hp] at hx
  linarith only [hx,hp.relative_pos (gibbs_law _) (gibbs_pos _) ht]

end LogRank.Signal
