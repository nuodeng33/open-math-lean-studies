module

public import LogRank.ShellPolynomial
public import LogRank.ShellKraw
public import LogRank.ShellWeight
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

/-! Fourier mass bounds the even moments of the number of agreements minus disagreements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Real
open scoped Classical
open Matrix Fork Halo Layers LogRankConjecture
variable {X Y I J : Type} {n d r k m : ℕ} {f : X → Y → Bool}
variable {a b s t : ℝ}

abbrev Points (n : ℕ) := Fin n → ZMod 2
variable {w : Points r → Points r → ℝ}

def avg (w : Points r → Points r → ℝ) (v : Points r → ℝ) :=
  ∑ i, ∑ j, w i j * v (i+j)

def coeff (w : Points r → Points r → ℝ) (x : Points r) :=
  avg w (walshChar x)

theorem avg_poly (w : Points r → Points r → ℝ) (d : ℕ) :
    avg w (fun t => poly r (R t) d) =
      (d.factorial:ℝ) * ∑ x ∈ univ.filter (fun x : Points r => cubeWeight x = d), coeff w x := by
  unfold coeff avg
  simp only [poly_layers,layerSum,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  ring

theorem jensen (hw : ∀ i j, 0 ≤ w i j) (hs : (∑ i, ∑ j, w i j) = 1) (k : ℕ) :
    (avg w (fun t => R t ^ 2))^k ≤ avg w (fun t => R t ^ (2*k)) := by
  let q (z : Points r × Points r) := w z.1 z.2
  have hq : ∑ z, q z = 1 := by rw [Fintype.sum_prod_type]; exact hs
  have h := (convexOn_pow (𝕜 := ℝ) k).map_sum_le
    (fun z _ => hw z.1 z.2) hq (p := fun z => R (z.1+z.2)^2) (fun _ _ => sq_nonneg _)
  simpa only [Fintype.sum_prod_type,smul_eq_mul,pow_mul,avg,q] using h

theorem moment (hw : ∀ i j, 0 ≤ w i j) (hs : (∑ i, ∑ j, w i j) = 1)
    (hf : ∀ x, 0 ≤ coeff w x) (hm : (∑ x, coeff w x) ≤ b)
    (hk : 0 < k) (hr : 2*k ≤ r) :
    (avg w (fun t => R t ^ 2))^k ≤
      (4:ℝ)^k * ((2*k).factorial : ℝ) * b + (40 * (k:ℝ) * r)^k := by
  apply (jensen hw hs k).trans
  have h := sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x : Points r => cubeWeight x = 2*k) univ)
    (fun x _ _ => hf x)
  calc
    _ ≤ ∑ i, ∑ j, w i j *
        (4^k * poly r (R (i+j)) (2*k) + (40 * (k:ℝ) * r)^k) := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (poly_bound_strong hk hr _) (hw i j)
    _ = 4^k * avg w (fun t => poly r (R t) (2*k)) + (40 * (k:ℝ) * r)^k := by
      simp only [avg, mul_add, sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
      simp only [Finset.mul_sum, mul_left_comm (w _ _) ((4:ℝ)^k)]
    _ ≤ _ := by
      rw [avg_poly, ← mul_assoc]
      gcongr
      exact h.trans hm

end LogRank.Shell
