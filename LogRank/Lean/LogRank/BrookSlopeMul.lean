module

public import LogRank.BrookSlope

/-! Differentiation of bilinear operations by finite expansion in one input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


section
variable {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]

theorem Tangent.bilinear [FiniteDimensional ℝ E] {a : ℝ → E} {b : ℝ → F} {a' : E} {b' : F}
    (ha : Tangent a a' t) (hb : Tangent b b' t) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    Tangent (fun s => B (a s) (b s)) (B a' (b t) + B (a t) b') t := by
  let e := Module.finBasis ℝ E
  have hh (v : E) (w : F) :
      (∑ i, (e.coord i v) • B (e i) w) = B v w := by
    let L := B.flip w
    change (∑ i, (e.repr v) i • L (e i)) = L v
    simp only [← map_smul,← map_sum,e.sum_repr]
  have ht : Tangent (fun u => ∑ i, (e.coord i (a u)) • B (e i) (b u))
      (∑ i, ((e.coord i a') • B (e i) (b t) + e.coord i (a t) • B (e i) b')) t :=
    Tangent.sum fun i _ => (hb.map (B (e i))).smul (ha (e.coord i))
  simp only [sum_add_distrib,hh] at ht
  exact ht
end

variable [FiniteDimensional ℝ R] {a b : ℝ → R} {a' b' : R}

theorem Tangent.mul (ha : Tangent a a' t) (hb : Tangent b b' t) :
    Tangent (fun s => a s * b s) (a' * b t + a t * b') t :=
  ha.bilinear hb (LinearMap.mul ℝ R)

theorem Tangent.pow (ha : Tangent a a' t) (k : ℕ) :
    Tangent (fun s => a s ^ k) ((k:ℝ) • (a t ^ (k-1) * a')) t := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_smul,pow_zero]
    exact Tangent.const _
  | succ k ih =>
    have hb := ih.mul ha
    simp only [pow_succ,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    cases k with
    | zero => simpa using hb
    | succ k =>
      simpa only [Nat.succ_sub_one,pow_succ,smul_mul_assoc,mul_right_comm _ a'] using hb

end LogRank.Square.Fast.Brook
