module

public import MeanPair.Vary
public import MeanPair.FirstExact
public import MeanPair.Recover

/-! MEAN-PAIR. The free seventh coefficient of the twelve avoids both lower determinants. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

def Recipe.raise (x : Recipe) (t : ℝ) := { x with w := x.w+t }

lemma stem_residue (a b u v w : ℝ) :
    residue (stem u v w) a b = w-a*v-b*u+2*a*b := by
  norm_num [residue,stem,coeff_X_pow]

lemma Recipe.raise_residue (x : Recipe) (a b t : ℝ) :
    residue (x.raise t).oct a b = residue x.oct a b+t := by
  simp only [oct,raise,stem_residue]
  ring

lemma raise_open (ho : OpenRows D r a b) (t : ℝ) :
    OpenRows (move D (X^7) t) r a b := by
  refine ⟨ho.1,ho.2.1,?_⟩
  simpa [pivot,move_coeff,coeff_X_pow] using ho.2.2

lemma raise_recover (ho : OpenRows D r a b) (t : ℝ) :
    recover (move D (X^7) t) r a b = (recover D r a b).raise t := by
  symm
  apply Recipe.Fits.unique _ (raise_open ho t)
  have h := recover_fits ho
  constructor
  · simpa [Recipe.raise,move_coeff,coeff_X_pow] using h.ten
  · simpa [Recipe.raise,move_coeff,coeff_X_pow] using h.nine
  · simp [Recipe.raise,move_coeff,coeff_X_pow]
    linear_combination h.seven
  · simpa [Recipe.raise,move_coeff,coeff_X_pow] using h.rten
  · simpa [Recipe.raise,move_coeff,coeff_X_pow] using h.rnine
  exact h.rseven

theorem guard_near (ho : OpenRows D r a b) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Guard (move D (X^7) t) r a b := by
  let x := recover D r a b
  filter_upwards [remove_one (residue x.oct x.d x.e),remove_one (residue x.oct a b)]
    with t h₁ h₂
  refine ⟨raise_open ho t,?_,?_⟩
  · rw [raise_recover ho,Recipe.raise_residue]
    exact h₁
  rw [raise_recover ho,Recipe.raise_residue]
  exact h₂

end
end MultiplicationBudget.MeanPair
