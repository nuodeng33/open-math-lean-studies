module

public import RankCompetition.TR05.JetLifting

/-!
Truncating a shifted path after rescaling its radial coordinate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial
variable {K : Type} [DecidableEq K]

/-- Congruence modulo the block length preserves every required coefficient. -/
theorem cut (q : ℕ) (S : Finset K) (p : K → ℝ[X]) :
    X ^ q ∣ item S (readPoly q p) - ∏ k ∈ S, p k := by
  induction S using Finset.induction_on with
  | empty => simp [item]
  | @insert i S hi ih =>
    have hx : X^q ∣ input (readPoly q p) i - p i := by
      refine X_pow_dvd_iff.mpr fun d hd => ?_
      rw [coeff_sub,input_coeff p i hd,sub_self]
    simp only [item,prod_insert hi]
    have he := dvd_add (dvd_mul_of_dvd_right ih (input (readPoly q p) i))
      (dvd_mul_of_dvd_left hx (∏ k ∈ S, p k))
    simp only [item] at he
    convert he using 1
    ring

def radial (e : K) (a : ℝ[X]) (p : K → ℝ[X]) (k : K) :=
  if k = e then a * p k else p k

theorem radial_prod {e : K} (a : ℝ[X]) (p : K → ℝ[X]) {S : Finset K} (he : e ∈ S) :
    ∏ k ∈ S, radial e a p k = a * ∏ k ∈ S, p k := by
  rw [← mul_prod_erase _ _ he,← mul_prod_erase _ p he]
  have h₁ : radial e a p e = a * p e := by simp [radial]
  rw [h₁,mul_assoc]
  have h₂ : ∏ i ∈ S.erase e, radial e a p i = ∏ i ∈ S.erase e, p i := by
    refine prod_congr rfl ?_
    intro i hi
    simp [radial,(mem_erase.mp hi).1]
  rw [h₂]

theorem read_scaled {e : K} (a : ℝ[X]) (p : K → ℝ[X]) {S : Finset K} (he : e ∈ S)
    (q : ℕ) :
    (item S (readPoly (q+1) (radial e a p))).coeff q =
      (a * ∏ k ∈ S, p k).coeff q := by
  have h := X_pow_dvd_iff.mp (cut (q+1) S (radial e a p)) q (Nat.lt_succ_self q)
  rwa [coeff_sub,radial_prod _ _ he,sub_eq_zero] at h

def shifted (v s : ℝ) (p : ℝ[X]) := taylor v (p.comp (C s * X))

theorem shift_product {q : ℕ} (v s : ℝ) (x : Fin q → K → ℝ) (S : Finset K) :
    ∏ k ∈ S, shifted v s (input x k) = shifted v s (item S x) := by
  induction S using Finset.induction_on with
  | empty => simp [item,shifted]
  | @insert i S hi ih =>
    rw [prod_insert hi,ih]
    rw [show item (insert i S) x = input x i * item S x from prod_insert hi]
    rw [shifted,shifted,shifted,mul_comp,taylor_mul]

def moveData (e : K) (a : ℕ) (M : ℝ[X]) (v t s : ℝ) {q : ℕ} (x : Fin q → K → ℝ) :=
  readPoly a (radial e (C t * M) (fun k => shifted v s (input x k)))

theorem moved_item {e : K} {S : Finset K} (he : e ∈ S) (a : ℕ)
    (M : ℝ[X]) (v t s : ℝ) {q : ℕ} (x : Fin q → K → ℝ) :
    (item S (moveData e (a+1) M v t s x)).coeff a =
        t * (M * shifted v s (item S x)).coeff a := by
  rw [moveData,read_scaled _ _ he,shift_product,mul_assoc,coeff_C_mul]

end RankCompetition.TR05.Jet
