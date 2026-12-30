import WordUnique
import Mathlib.Algebra.MonoidAlgebra.Basic

namespace WordOperator
open MonoidAlgebra
noncomputable section

variable {G : Type*} [Group G] (g : G) (m c : ℤ)

def ray : ℤ[G] := ((1 + m*c : ℤ) : ℤ[G]) - MonoidAlgebra.single g 1

def score (n : ℕ) (t : ℕ → ℤ[G]) : ℤ[G] :=
  ∑ j ∈ Finset.range (n+1), (m : ℤ[G])^(n-j) * (ray g m c ^ j * t j)

theorem ray_step (v : ℤ[G]) :
    (fun i => (ray g m c * v).coeff i) =
      step (fun i => g⁻¹ * i) m c (fun i => v.coeff i) := by
  ext i
  rw [ray, sub_mul, ← zsmul_eq_mul, coeff_sub, sub_apply, coeff_smul_apply,
      coeff_single_mul_apply, one_mul, smul_eq_mul]
  rfl

theorem ray_pow (n : ℕ) (v : ℤ[G]) :
    (fun i => (ray g m c ^ n * v).coeff i) =
      liftStep (fun i => g⁻¹ * i) m c n (fun i => v.coeff i) := by
  induction n generalizing v with
  | zero => simp [liftStep]
  | succ n ih =>
    rw [pow_succ, mul_assoc, liftStep, ← ray_step]
    exact ih _

theorem score_coeff (n : ℕ) (t : ℕ → ℤ[G]) :
    (fun i => (score g m c n t).coeff i) =
      block (fun i => g⁻¹ * i) m c (fun j i => (t j).coeff i) n := by
  ext i
  rw [score, coeff_sum, sum_apply, block, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Int.cast_pow, ← zsmul_eq_mul, coeff_smul_apply, Pi.smul_apply]
  exact congrArg (fun x => m ^ (n-j) • x) (congrFun (ray_pow g m c j (t j)) i)

variable [Fintype G] {m c}

theorem direct (hm : 0 < m) {L : ℤ} (hL : 0 ≤ L) (hc : 2*L < c)
    (n : ℕ) (t : ℕ → ℤ[G]) (u : ℤ[G])
    (ht : ∀ j ≤ n, ∀ i, |(t j).coeff i| ≤ L)
    (hu : ∀ i, |u.coeff i| ≤ L) :
    score g m c n t = score g m c n (fun _ => u) ↔ ∀ j ≤ n, t j = u := by
  constructor
  · intro he
    have h := congrArg (fun v : ℤ[G] => fun i => v.coeff i) he
    rw [score_coeff, score_coeff] at h
    have hv := (diagonal (fun i => g⁻¹ * i) hm hL hc n
      (fun j i => (t j).coeff i) (fun i => u.coeff i) ht hu).mp h
    intro j hj
    exact MonoidAlgebra.ext (Finsupp.ext (fun i => congrFun (hv j hj) i))
  · intro he
    unfold score
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [he j (by omega)]

theorem three (hm : 0 < m) (n : ℕ) (t : ℕ → ℤ[G]) (u : ℤ[G])
    (ht : ∀ j ≤ n, ∀ i, |(t j).coeff i| ≤ 1)
    (hu : ∀ i, |u.coeff i| ≤ 1) :
    score g m 3 n t = score g m 3 n (fun _ => u) ↔ ∀ j ≤ n, t j = u :=
  direct g hm (by decide : (0:ℤ) ≤ 1) (by decide) n t u ht hu

end
end WordOperator
