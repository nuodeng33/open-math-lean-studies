module

public import RankCompetition.NR01.TransferOddLinks
public import RankCompetition.NR01.TransferArcPosition

/-! Multiply slack by twice the cosine of the half-angle.
Every entry belongs to the real cyclotomic field at order n,
even when n is even. This lets us track signs at all its
primitive powers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Polynomial
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Transfer.Scale
open OddPower Diagonals Arc

variable {n k d : ℕ}

lemma generator_re (d : ℕ) :
    (generator n ^ d).re = cos (2*(d:ℝ)*theta n) := by
  have hh : generator n ^ d =
      Complex.exp (((2*(d:ℝ)*theta n : ℝ) : ℂ)*Complex.I) := by
    rw [generator,← Complex.exp_natCast_mul]
    unfold theta
    push_cast
    congr 1
    ring
  rw [hh,Complex.exp_ofReal_mul_I_re]

lemma turning (hn : 0 < n) (d k : ℕ) :
    Rel n k (cos (2*(d:ℝ)*theta n)) (cos (2*(d:ℝ)*(k*theta n))) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let z := generator n
  have hζ : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hh : (z ^ d)^n = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one (conj_root hh)
  change z ^ j = _ at hj
  refine ⟨X^d+X^j,1+1,?_,?_,by rw [map_add,map_one];norm_num⟩
  · rw [map_add,map_pow,map_pow,aeval_X,map_add,map_one,← generator_re]
    change z^d + z^j = _
    rw [hj,trace_real]
    ring
  rw [map_add,map_pow,map_pow,aeval_X,map_add,map_one,← pow_mul,← pow_mul,
    Nat.mul_comm k d,Nat.mul_comm k j,pow_mul,pow_mul]
  change (z^d)^k + (z^j)^k = _
  rw [hj,← map_pow,trace_real,← pow_mul]
  unfold z
  rw [generator_re]
  push_cast
  ring_nf

def scaled (x : ℝ) (d : ℕ) := 2*cos x*(cos x-cos ((2*d+1)*x))

lemma scaled_cos (x : ℝ) (d : ℕ) :
    scaled x d = 1 + cos (2*1*x) - cos (2*d*x) - cos (2*((d+1:ℕ) : ℝ)*x) := by
  have he : 2*((d+1:ℕ):ℝ)*x = (2*d+1)*x+x := by push_cast;ring
  have hh : 2*(d:ℝ)*x = (2*d+1)*x-x := by ring
  rw [scaled,he,hh,mul_one,cos_add,cos_sub,cos_two_mul]
  ring

lemma scaled_sin (x : ℝ) (d : ℕ) :
    scaled x d = 4*cos x * sin (d*x) * sin ((d+1)*x) := by
  have he : (2*(d:ℝ)+1)*x = (d+1)*x+d*x := by ring
  have hh : cos x = cos (((d:ℝ)+1)*x-d*x) := by congr 1;ring
  rw [scaled,he,cos_add]
  nth_rw 2 [hh]
  rw [cos_sub]
  ring

lemma turn (hn : 0 < n) (d k : ℕ) :
    Rel n k (scaled (theta n) d) (scaled (k*theta n) d) := by
  have h₀ : Rel n k 1 1 := ⟨1,1,by simp,by simp,by simp⟩
  have h₁ := turning hn 1 k
  simp only [Nat.cast_one] at h₁
  rw [scaled_cos,scaled_cos]
  exact ((h₀.add h₁).sub (turning hn d k)).sub (turning hn (d+1) k)

end RankCompetition.NR01.Transfer.Scale
