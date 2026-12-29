module

public import RankCompetition.TR05.JetTerminalPairs

/-!
Use the coefficients 1,2,… at all primary rows and 1,1,… at the last row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
open RankCompetition.TR05.Confluence

def flat (N : ℕ) : ℝ[X] := package N (fun _ => 1)
def firstSignal (N : ℕ) : ℝ[X] := X * flat N * flat N
def finalSignal (N : ℕ) : ℝ[X] := X * flat N

theorem flat_coeff (f : ℝ[X]) {j : ℕ} (hj : j<N) :
    (flat N*f).coeff j = ∑ i ∈ range (j+1), f.coeff i := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hm : (flat N).coeff (j-i) = 1 :=
    package_coeff N (fun _ => 1) ⟨j-i,by omega⟩
  rw [hm,mul_one]

theorem high_pass (f : A → ℝ[X]) (i : A) {j : ℕ} (hj : j<N) :
    (finalSignal N*f i).coeff j = before (fun t b => (f b).coeff t) j i := by
  cases j with
  | zero => simp [finalSignal,mul_assoc,start]
  | succ j =>
    rw [finalSignal,mul_assoc,coeff_X_mul,flat_coeff _ (by omega)]
    simp only [before,Finset.sum_apply]

theorem low_pass (f : A → ℝ[X]) (i : A) {j : ℕ} (hj : j<N) :
    (firstSignal N*f i).coeff j = before (upto (fun t b => (f b).coeff t)) j i := by
  rw [firstSignal,mul_assoc]
  rw [show X*flat N = finalSignal N from rfl,high_pass (fun b => flat N * f b) i hj]
  simp only [before,Finset.sum_apply]
  apply sum_congr rfl
  intro l hl
  have := mem_range.mp hl
  rw [flat_coeff _ (by omega)]
  simp only [upto,before,Finset.sum_apply]

def route (N : ℕ) (i j : I) (F : Finset I) (t : ℝ) (l : I) : ℝ[X] :=
  (if l=i then 1 else 0) +
    (if l∈F then C (t^2)*firstSignal N else 0) +
    (if l=j then C (t^3)*finalSignal N else 0)

theorem route_coeff (i j : I) (F : Finset I) (t : ℝ) (l : I)
    (f : A → ℝ[X]) (a : A) {r : ℕ} (hr : r<N) :
    (route N i j F t l * f a).coeff r = (if l=i then (f a).coeff r else 0) +
      t^2 * (if l∈F then before (upto (fun t b => (f b).coeff t)) r a else 0) +
      t^3 * (if l=j then before (fun t b => (f b).coeff t) r a else 0) := by
  unfold route
  simp only [add_mul,coeff_add]
  split_ifs <;> simp only [mul_assoc,coeff_C_mul,zero_mul,coeff_zero,one_mul,mul_zero,
    low_pass f a hr,high_pass f a hr]

end Terminal

end RankCompetition.TR05.Jet
