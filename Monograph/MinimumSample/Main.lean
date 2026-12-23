module

public import MinimumSample.Bound

@[expose] public section
namespace MultiplicationBudget.MinimumSample
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] {x : A → ℕ} {w : ℕ → ℝ} {k n : ℕ} {t : ℝ}
variable {B : Type} [Fintype B] {y : B → ℤ} {a : ℤ}


variable [Nonempty A] {T : ℝ}

def payment (T t : ℝ) (x : A → ℕ) (z : ℕ) :=
  (2:ℝ)^(25:ℕ) * 2^(-T + 8*t*(((prior x z:ℝ)+1)/Fintype.card A))

lemma absorb (t T : ℝ) (x : A → ℕ) (room : 2*t ≤ Fintype.card A) (z : ℕ) :
    payment T t x z ≤ ((2:ℝ)^(29:ℕ)*2^(-T))*weight t x z := by
  have exp : 8*t/(Fintype.card A:ℝ) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [room]
  have units : (2:ℝ)^(8*t/(Fintype.card A:ℝ)) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) exp).trans (by norm_num)
  have eq : -T + 8*t*(((prior x z:ℝ)+1)/Fintype.card A) =
      -T + 8*t*((prior x z:ℝ)/Fintype.card A) + 8*t/(Fintype.card A:ℝ) := by ring
  have hp : (0:ℝ) < 2 := by norm_num
  rw [payment,eq,Real.rpow_add hp,Real.rpow_add hp]
  unfold weight
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    units (by positivity)) (by positivity))
  exact le_of_eq (by ring)

theorem integrate_minimum {q : ℕ} (inj : Function.Injective x)
    (ht : 4 ≤ t) (room : 2*t ≤ Fintype.card A) (large : 64*t ≤ q) (small : (q:ℝ) ≤ 65*t)
    (intervals : ∀ i a, mass y a (x i) ≤ payment T t x (x i)) (a : ℤ) :
    atom (fun u : (Fin q → A) × B => samples (cast x) q u.1 + y u.2) a ≤
      2^37*(t/Fintype.card A)*(2:ℝ)^(-T) := by
  cases q with
  | zero => push_cast at large;linarith only [ht,large]
  | succ n =>
    have many : 16*t ≤ n := by push_cast at large;linarith only [ht,large]
    have pos : 0 < n := Nat.cast_pos.mp (by linarith only [ht,many] : (0:ℝ) < n)
    have : NeZero n := ⟨pos.ne'⟩
    have tp : 0 ≤ t := by linarith only [ht]
    have limit := maximum_atom (n := n) inj tp many
      (by positivity : 0 ≤ (2:ℝ)^(29:ℕ)*2^(-T))
      (fun i z => (intervals i z).trans (absorb t T x room _)) a
    refine limit.trans ?_
    simp only [div_eq_mul_inv]
    have price := mul_le_mul_of_nonneg_right small
      (by positivity : 0 ≤ (2:ℝ)^(-T)*(Fintype.card A:ℝ)⁻¹)
    linarith only [price,mul_nonneg tp (by positivity : 0 ≤ (2:ℝ)^(-T)*(Fintype.card A:ℝ)⁻¹)]

end
end MultiplicationBudget.MinimumSample
