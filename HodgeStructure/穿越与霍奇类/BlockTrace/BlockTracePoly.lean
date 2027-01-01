import BlockTraceSquare
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Support

noncomputable section
namespace BlockTrace

open Polynomial

variable {K R : Type*} [Field K] [CommRing R] {w u v d e : R} {b h : ℕ}

theorem inside (hw : Small w) (hU : At w b u) (hb : 0 < b)
    (f : K →+* R) {P : K[X]} (hp : P ≠ 0) :
    At w (b*P.natTrailingDegree) (eval₂RingHom f u P) := by
  change At w _ (∑ i ∈ P.support, f (P.coeff i) * u^i)
  apply first_term hw P.support _ (fun i => b*i) _ (natTrailingDegree_mem_support_of_ne_zero hp)
  · exact fun j hj hne => Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp _ hj) hne) hb
  · intro i hi
    have h := (isUnit_iff_ne_zero.mpr (mem_support_iff.mp hi)).map f
    simpa only [zero_add] using at_mul (at_unit w h) (at_pow hU i)

def score (b h : ℕ) (P : K[X][X]) (j : ℕ) :=
  weight b h ((P.coeff j).natTrailingDegree,j)

def two (f : K →+* R) (u d : R) : K[X][X] →+* R := eval₂RingHom (eval₂RingHom f u) d

theorem outside (hw : Small w) (hU : At w b u) (hD : At w (h*b+1) d)
    (hb : 0 < b) (f : K →+* R) (P : K[X][X]) (i : ℕ) (hi : i ∈ P.support) :
    At w (score b h P i) (eval₂RingHom f u (P.coeff i)*d^i) :=
  at_mul (inside hw hU hb f (mem_support_iff.mp hi)) (at_pow hD i)

theorem joint (hw : Small w) (hU : At w b u) (hD : At w (h*b+1) d)
    (hV : At w b v) (hE : At w (h*b+1) e)
    (f : K →+* R) {P : K[X][X]} (hp : P ≠ 0) (hd : P.natDegree < b) :
    ∃ i, At w i (two f u d P) ∧ At w i (two f v e P) := by
  have hb : 0 < b := by omega
  refine simultaneous hw (support_nonempty.mpr hp)
    (fun j => eval₂RingHom f u (P.coeff j)*d^j)
    (fun j => eval₂RingHom f v (P.coeff j)*e^j) (score b h P) ?_ ?_
  · intro i hi j hj eq
    exact congrArg Prod.snd (no_collision (h:=h) (lt_of_le_of_lt
      (le_natDegree_of_mem_supp _ hi) hd) (lt_of_le_of_lt (le_natDegree_of_mem_supp _ hj) hd) eq)
  · exact fun i hi => ⟨outside hw hU hD hb f P i hi,outside hw hV hE hb f P i hi⟩

end BlockTrace
