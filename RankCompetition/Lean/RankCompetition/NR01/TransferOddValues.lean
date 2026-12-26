module

public import RankCompetition.NR01.TransferOddMap

/-! The square and cube evaluations of any angular cosine
appearing in a slack entry. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Polynomial
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Transfer.OddPower

variable {n : ℕ} {x : ℝ}

def doubled (x : ℝ) := 1 - 2*x^2
def cubed (x : ℝ) := 4*x^3 - 3*x
def quadratic (c x : ℝ) := 4*x^2 + 4*c*x + 4*c^2 - 3

lemma cube_difference (c x : ℝ) :
    cubed c - cubed x = (c-x)*quadratic c x := by
  unfold cubed quadratic
  ring

lemma cube_sum (c x : ℝ) :
    cubed c + cubed x = (c+x)*quadratic c (-x) := by
  unfold cubed quadratic
  ring

lemma EntryCos.square (h : EntryCos n x) (hn : 0 < n) : Rel n 2 x (doubled x) := by
  obtain ⟨z,hz,hx⟩ := h
  obtain ⟨P,hP,hP'⟩ := root_polynomial hn hz
  refine ⟨-P,1+1,?_,?_,by rw [map_add,map_one];norm_num⟩
  · rw [map_neg,hP,hx]
    push_cast
    rw [map_add,map_one]
    ring
  rw [map_neg,hP',hx,doubled]
  push_cast
  rw [map_add,map_one]
  ring

lemma EntryCos.cube (h : EntryCos n x) (hn : 0 < n) : Rel n 3 x (cubed x) := by
  obtain ⟨z,hz,hx⟩ := h
  let _ : NeZero n := ⟨hn.ne'⟩
  have hζ : IsPrimitiveRoot (generator n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨i,_,hi⟩ := hζ.eq_pow_of_pow_eq_one hz
  obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one (conj_root hz)
  refine ⟨-(X^i+X^j),1+1,?_,?_,by rw [map_add,map_one];norm_num⟩
  · rw [map_neg,map_add,map_pow,map_pow,aeval_X,hi,hj,trace_real,hx]
    push_cast
    rw [map_add,map_one]
    ring
  rw [map_neg,map_add,map_pow,map_pow,aeval_X,← pow_mul,← pow_mul,Nat.mul_comm 3 i,
    Nat.mul_comm 3 j,pow_mul,pow_mul,hi,hj]
  have hh : z^3+(conj z)^3 = (z+conj z)^3 - 3*(z+conj z) := by
    linear_combination -3*(z+conj z)*unit_root hn hz
  rw [hh,trace_real,hx,cubed]
  push_cast
  rw [map_add,map_one]
  ring

end RankCompetition.NR01.Transfer.OddPower
