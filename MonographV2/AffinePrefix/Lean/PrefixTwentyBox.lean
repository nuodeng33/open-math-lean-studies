import StructureCompetition.PrefixFamilies.ExactFilter
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
open Polynomial
namespace MF25.PrefixTwenty
abbrev P := Polynomial ℝ

/-- Degree cap and the two known extremal evaluations, without any
nonvanishing hypothesis for intermediate expressions. -/
structure Box (n : ℕ) where
  poly : P
  hi : ℝ
  lo : ℝ
  cap : poly.natDegree ≤ n
  head : poly.coeff n = hi
  tail : poly.eval 0 = lo

def cn (a : ℝ) : Box 0 := ⟨C a,a,a,by simp,by simp,by simp⟩
def ind : Box 1 := ⟨X,1,0,by simp,by simp,by simp⟩
def Box.raise {d e : ℕ} (a : Box d) (h : d<e) : Box e :=
  ⟨a.poly,0,a.lo,a.cap.trans h.le, coeff_eq_zero_of_natDegree_lt (a.cap.trans_lt h), a.tail⟩
def Box.add {d : ℕ} (a b : Box d) : Box d :=
  ⟨a.poly+b.poly,a.hi+b.hi,a.lo+b.lo,natDegree_add_le_of_degree_le a.cap b.cap,
    by simp only [coeff_add,a.head,b.head], by simp only [eval_add,a.tail,b.tail]⟩
def Box.sub {d : ℕ} (a b : Box d) : Box d :=
  ⟨a.poly-b.poly,a.hi-b.hi,a.lo-b.lo,(natDegree_sub_le ..).trans (max_le a.cap b.cap),
    by simp only [coeff_sub,a.head,b.head],by simp only [eval_sub,a.tail,b.tail]⟩
def Box.mul {d e : ℕ} (a : Box d) (b : Box e) : Box (d+e) :=
  ⟨a.poly*b.poly,a.hi*b.hi,a.lo*b.lo,(natDegree_mul_le ..).trans (Nat.add_le_add a.cap b.cap),
    by rw [coeff_mul_add_eq_of_natDegree_le a.cap b.cap,a.head,b.head],
    by simp only [eval_mul,a.tail,b.tail]⟩
def Box.scale {d : ℕ} (k : ℝ) (a : Box d) : Box d :=
  ⟨C k * a.poly,k*a.hi,k*a.lo,(natDegree_C_mul_le ..).trans a.cap,
    by rw [coeff_C_mul,a.head], by rw [eval_mul,eval_C,a.tail]⟩
/-- An odd ninth degree numerator cannot have all roots absorbed by the
excluded pole if its value there is nonzero. -/
theorem outside_pole (q : Box 9) (h : 0 < q.hi) (z : q.lo ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ q.poly.eval t = 0 := by
  let p := q.poly
  have pd : p.natDegree=9 := natDegree_eq_of_le_of_coeff_ne_zero q.cap (q.head.trans_ne h.ne')
  have pl : 0 < p.leadingCoeff := by rwa [leadingCoeff,pd,q.head]
  have d : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨b,hb⟩ := ((p.tendsto_atTop_of_leadingCoeff_nonneg d pl.le).eventually_gt_atTop 0).exists
  let f := p.comp (-X)
  have df : f.natDegree = 9 := by simp [f,natDegree_comp,pd]
  have lf : f.leadingCoeff ≤ 0 := by norm_num [f,comp_neg_X_leadingCoeff_eq,pd]; exact pl.le
  have dg : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨c,hc⟩ := ((f.tendsto_atBot_of_leadingCoeff_nonpos dg lf).eventually_lt_atBot 0).exists
  have hc' : p.eval (-c) < 0 := by simpa [f,eval_comp] using hc
  obtain ⟨t,ht⟩ := intermediate_value_univ (-c) b p.continuous ⟨hc'.le,hb.le⟩
  exact ⟨t,fun e => z (q.tail.symm.trans (e ▸ ht)),ht⟩
end MF25.PrefixTwenty
