module

public import LogRank.ThermoTwice

/-! Exact heat conjugation of the creation operator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
variable {M : Matrix I (I × I) ℝ} {w ρ κ g σ b : I → ℝ}
    {r ε a : ℝ} {Q : FieldOf I} {H : I → FieldOf I}
open Celsius

def warm (t : ℝ) (g σ : I → ℝ) (i : I) := σ i * exp (t*g i)

omit [Fintype I] in
theorem warm_nozzle (r a : ℝ) (g σ : I → ℝ) (i : I) :
    nozzle r (warm a g σ) i * exp (a*g i) = nozzle r σ i := by
  rw [nozzle,nozzle,warm,← mul_assoc,mul_inv,mul_assoc,
    inv_mul_cancel₀ (exp_pos _).ne',mul_one]

theorem heat_treat {k : ℕ} (r a : ℝ) (g σ : I → ℝ) (A : BranchMap I h)
    (hw : ∀ i, Within k (H i)) (o : I) :
    heat a g (treat A (nozzle r σ) H o) =
      treat A (nozzle r (warm a g σ)) (fun i => heat a g (H i)) o := by
  simp only [heat,treat,Celsius.tint_sum,Celsius.tint_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [word_tint _ x (hw i),smul_smul,← Complex.ofReal_mul,mul_assoc,gain,
    ← prod_mul_distrib]
  simp only [warm_nozzle]

theorem heat_shift {k : ℕ} (M : Matrix I (I × I) ℝ) (d : ℕ)
    (w σ g : I → ℝ) (r a : ℝ) (hw : ∀ i, Within k (H i)) (o : I) :
    heat a g (Brook.shift M d w (nozzle r σ) H o) =
      Brook.shift M d w (nozzle r (warm a g σ)) (fun i => heat a g (H i)) o := by
  rw [Brook.shift,heat,Celsius.tint_sum,Brook.shift]
  exact sum_congr rfl fun n _ => heat_treat r a g σ _ hw o

theorem heat_fire {k : ℕ} (M : Matrix I (I × I) ℝ) (d : ℕ)
    (w σ g : I → ℝ) (r a : ℝ) (hw : ∀ i, Within k (H i)) :
    heat a g (fire M d w (nozzle r σ) σ H) =
      fire M d w (nozzle r (warm a g σ)) (warm a g σ) (fun i => heat a g (H i)) := by
  rw [fire,heat,Celsius.tint_sum,fire]
  refine sum_congr rfl fun i _ => ?_
  rw [← heat_shift M d w σ g r a hw i,Celsius.tint_mul,Celsius.tint_var,Celsius.tint_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,mul_comm (exp _),
    mul_smul_comm]
  rfl

end LogRank.Thermo
