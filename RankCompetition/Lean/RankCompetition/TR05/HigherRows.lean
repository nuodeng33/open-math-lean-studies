module

public import RankCompetition.TR05.RowHigh
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Mixed second and third derivatives of the actual monomial coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


variable (s : Finset K) (x a b c z : K → ℝ)

def third : ℝ := ∑ i ∈ s, a i * dd (s.erase i) x b c

theorem transpose (F : K → K → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, F i j) = ∑ j ∈ s, ∑ i ∈ s.erase j, F i j := by
  have he (i : K) : s.erase i = s.filter (fun j => j ≠ i) := by
    ext j; simp [and_comm]
  simp_rw [he,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [ne_comm]

theorem second_swap : dd s x a b = dd s x b a := by
  simp only [dd,d,mul_sum]
  rw [transpose s (fun i j => a i * (b j * m ((s.erase i).erase j) x))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [erase_right_comm,mul_left_comm]

theorem third_swap : third s x a b c = third s x b a c := by
  simp only [third,dd,mul_sum]
  rw [transpose s (fun i j => a i * (b j * d ((s.erase i).erase j) x c))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [erase_right_comm,mul_left_comm]

theorem third_last : third s x a b c = third s x a c b := by
  refine sum_congr rfl fun i _ => ?_
  rw [second_swap]

theorem dd_linear (u : ℝ) : dd s x (u • a) b = u * dd s x a b := by
  simp only [dd,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem dd_zero_velocity : dd s x 0 b = 0 := by simp [dd]

theorem third_zero : third s x a b 0 = 0 := by simp [third,dd,d]

theorem first_line :
    HasDerivAt (fun t : ℝ => d s (x+t • a) b) (dd s x b a) 0 := by
  simpa only [d,dd] using HasDerivAt.fun_sum (u:=s)
    (A:=fun i (t : ℝ) => b i * m (s.erase i) (x+t • a))
    (A':=fun i => b i * d (s.erase i) x a)
    (fun i _ => (m_line _ x a).const_mul (b i))

theorem second_line :
    HasDerivAt (fun t : ℝ => dd s (x+t • a) (b+t • c) z)
      (dd s x c z + third s x b z a) 0 := by
  have h := HasDerivAt.fun_sum (u:=s)
    (A:=fun i (t : ℝ) => (b i+t*c i) * d (s.erase i) (x+t • a) z)
    (A':=fun i => c i * d (s.erase i) x z + b i * dd (s.erase i) x z a)
    (fun i _ => by simpa using (line (b i) (c i)).fun_mul (first_line _ x a z))
  simpa only [dd,third,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib] using h

theorem derivative_line :
    HasDerivAt (fun t : ℝ => d s x (a+t • b)) (d s x b) 0 := by
  simpa only [d,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
    HasDerivAt.fun_sum (u:=s)
      (A:=fun i t => (a i + t*b i) * m (s.erase i) x)
      (A':=fun i => b i * m (s.erase i) x)
      (fun i _ => (line (a i) (b i)).mul_const _)

theorem diagonal_line :
    HasDerivAt (fun t : ℝ => dd s x (a+t • b) (a+t • b))
      (dd s x b a + dd s x a b) 0 := by
  have h := HasDerivAt.fun_sum (u:=s)
    (A:=fun i t => (a i+t*b i) * d (s.erase i) x (a+t • b))
    (A':=fun i => b i * d (s.erase i) x a + a i * d (s.erase i) x b)
    (fun i _ => by simpa using (line (a i) (b i)).fun_mul (derivative_line _ x a b))
  simpa only [dd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib] using h

theorem cubic_line :
    HasDerivAt (fun t : ℝ => third s x (a+t • b) (a+t • b) (a+t • b))
      (3 * third s x a a b) 0 := by
  have h := HasDerivAt.fun_sum (u:=s)
    (A:=fun i t => (a i+t*b i) * dd (s.erase i) x (a+t • b) (a+t • b))
    (A':=fun i => b i * dd (s.erase i) x a a +
      a i * (dd (s.erase i) x b a + dd (s.erase i) x a b))
    (fun i _ => by simpa using (line (a i) (b i)).fun_mul (diagonal_line _ x a b))
  have e : 3 * third s x a a b =
      third s x b a a + (third s x a b a + third s x a a b) := by
    rw [third_swap s x b a,third_last s x a b]
    ring
  rw [e]
  simpa only [third,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib] using h

end RankCompetition.TR05.Confluence
