module

public import LogRank.BrookFlux
public import LogRank.BrookReadShow
public import LogRank.BrookRead

/-! Fock energies at scale r, by applying the uniform tensor transfer at the smaller scale α. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {r α : ℝ} {L : R →ₗ[ℝ] ℝ} {x : I → R}
variable {M : Matrix I (I × I) ℝ} {w v : I → ℝ}

def raw (d : ℕ) (L : R →ₗ[ℝ] ℝ) (r : ℝ) (x : I → R)
    (w : I → ℝ) (a : R) : FieldOf I :=
  showAt d L (tone r w x) a

def moved (d : ℕ) (L : R →ₗ[ℝ] ℝ) (r : ℝ) (x : I → R)
    (M : Matrix I (I × I) ℝ) (w v : I → ℝ) (a : R) : FieldOf I :=
  picture M d r w v x (wordShift L a)

theorem moved_show (d : ℕ) (L : R →ₗ[ℝ] ℝ) (r : ℝ) (x : I → R)
    (M : Matrix I (I × I) ℝ) (w v : I → ℝ) (a : R) :
    moved d L r x M w v a = showAt d L (tone r v (chart M d w x)) a :=
  showAt_initial ..

private theorem transfer {y : I → R} (hr : r^2 = d*α^2)
    (ht : ∀ X, 0 ≤ X → ∀ G : R →ₗ[ℝ] ℝ,
      (∀ n, 1 ≤ n → n ≤ d → α^(2*n) * en (tensorRead G x n) ≤ X) →
      ∀ n, 1 ≤ n → n ≤ d → α^(2*n) * en (tensorRead G y n) ≤ 2^(12*d) * X)
    (G : R →ₗ[ℝ] ℝ) :
    sqMean d (showAt d G (r • y) 1) ≤
      2^(15*d) * sqMean d (showAt d G (r • x) 1) := by
  have hl := showAt_tensor_lower hr.ge G x
  have hn := sqMean_nn (N := d) (showAt d G (r • x) 1)
  have he (n : ℕ) (h : n ≤ d) :
      α^(2*n) * en (tensorRead G y n) ≤
        2^(12*d) * sqMean d (showAt d G (r • x) 1) := by
    cases n with
    | zero =>
      have hh : en (tensorRead G y 0) = en (tensorRead G x 0) := by simp [en_sum,tensorRead]
      rw [hh]
      exact (hl 0 (Nat.zero_le _)).trans
        (le_mul_of_one_le_left hn (one_le_pow₀ (by norm_num)))
    | succ n => exact ht _ hn G (fun i _ hi => hl i hi) _ (by omega) h
  apply (showAt_tensor_upper zero_le_one (by simpa only [one_mul] using hr.le) he).trans
  rw [← mul_assoc,show 15*d = 3*d+12*d by omega,pow_add,pow_mul (2:ℝ) 3]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      (by positivity)) hn

theorem moved_le_raw (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hm : Cost M 16) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1) (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (L : R →ₗ[ℝ] ℝ) (a : R) :
    sqMean d (moved d L r x M w v a) ≤ 2^(15*d) * sqMean d (raw d L r x w a) := by
  rw [raw,← showAt_initial]
  exact transfer hr (fun _ h => chart_read hx hp hm hw hv ha h) _

theorem raw_le_moved (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hm : Cost M 16) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1) (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (L : R →ₗ[ℝ] ℝ) (a : R) :
    sqMean d (raw d L r x w a) ≤ 2^(15*d) * sqMean d (moved d L r x M w v a) := by
  rw [raw,← showAt_initial]
  exact transfer hr (fun _ h => unchart_read hx hp hm hw hv ha h) _

end LogRank.Iris
