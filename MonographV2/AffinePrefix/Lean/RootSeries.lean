module
public import Mathlib.Tactic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.PowerSeries.Basic

/-! The formal root of a power series with constant one is determined successively.
The same rational recursion works for a symbolic input. -/
@[expose] public section
namespace MF25.ChapterSix.RootGeneral
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

open PowerSeries

theorem power_row {p q : PowerSeries ℝ} (hp : coeff 0 p = 1) (hq : coeff 0 q = 1)
    (n k : ℕ) (agree : ∀ j < k, coeff j p = coeff j q) :
    coeff k (p^n) - coeff k (q^n) = (n:ℝ) * (coeff k p - coeff k q) := by
  let A := ∑ i ∈ Finset.range n, p^i * q^(n-1-i)
  have hz : coeff 0 A = (n:ℝ) := by
    rw [coeff_zero_eq_constantCoeff_apply] at hp hq ⊢
    simp [A,hp,hq]
  rw [←map_sub,←geom_sum₂_mul]
  change coeff k (A*(p-q)) = _
  rw [mul_comm A,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Nat.sub_self,hz,map_sub]
  have van : (∑ i ∈ Finset.range k, coeff i (p-q) * coeff (k-i) A) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_sub,agree _ (Finset.mem_range.mp hi),sub_self,zero_mul]
  rw [van,zero_add,mul_comm]

theorem root_agree {p q : PowerSeries ℝ} (hp : coeff 0 p = 1) (hq : coeff 0 q = 1)
    {n : ℕ} (hn : 0 < n) (k : ℕ) (he : ∀ j ≤ k, coeff j (p^n) = coeff j (q^n)) :
    coeff k p = coeff k q := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have a := power_row hp hq n k (fun j hj => ih j hj (fun i hi => he i (by omega)))
    rw [he k le_rfl,sub_self] at a
    exact sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left (by positivity))

variable {A : Type} [CommRing A] [Algebra ℚ A]

def step (n : ℕ) (a : ℕ → A) : ℕ → A
  | 0 => 1
  | k+1 =>
    let p : PowerSeries A := mk (fun j => if _h : j < k+1 then step n a j else 0)
    algebraMap ℚ A (1 / (n:ℚ)) * (a (k+1) - coeff (k+1) (p^n))
termination_by k => k
decreasing_by exact _h

def series (n : ℕ) (p : PowerSeries A) : PowerSeries A :=
  mk (step n (fun i => coeff i p))

theorem series_zero (n : ℕ) (p : PowerSeries A) : coeff 0 (series n p) = 1 := by
  rw [series,coeff_mk,step]

theorem series_pow {n : ℕ} (hn : 0 < n) {p : PowerSeries ℝ} (hp : coeff 0 p = 1) :
    series n p ^ n = p := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    have h := series_zero n p
    rw [coeff_zero_eq_constantCoeff_apply] at h hp
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,h,one_pow,←hp,coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    let F := series n p
    let q : PowerSeries ℝ := mk (fun j => if _h : j < k+1 then coeff j F else 0)
    have agree (i : ℕ) (hi : i < k+1) : coeff i F = coeff i q := by
      unfold q; rw [coeff_mk,dite_eq_left hi]
    have hz : coeff 0 q = 1 := (agree 0 (by omega)).symm.trans (series_zero n p)
    have equ := power_row (series_zero n p) hz n (k+1) agree
    have z : coeff (k+1) q = 0 := by unfold q; rw [coeff_mk,dite_eq_right (by omega)]
    have recu : coeff (k+1) (series n p) =
        (1/(n:ℝ))*(coeff (k+1) p - coeff (k+1) (q^n)) := by
      conv_lhs => rw [series,coeff_mk,step]
      simp only [q,F,series,coeff_mk,map_div₀,map_one,map_natCast]
    rw [z,sub_zero,recu,←mul_assoc,mul_one_div_cancel (by positivity)] at equ
    linarith

theorem formal_root {n : ℕ} (hn : 0 < n) {p : PowerSeries ℝ} (hp : coeff 0 p = 1) :
    ∃! q : PowerSeries ℝ, coeff 0 q = 1 ∧ q^n = p := by
  refine ⟨series n p,⟨series_zero n p,series_pow hn hp⟩,fun q h => ?_⟩
  exact PowerSeries.ext fun k => root_agree h.1 (series_zero n p) hn k
    (by rw [h.2,series_pow hn hp]; simp)

#print axioms formal_root
end
end MF25.ChapterSix.RootGeneral
