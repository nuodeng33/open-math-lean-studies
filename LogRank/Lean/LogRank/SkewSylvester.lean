module

public import LogRank.GaussianTable

/-! A skew solution of a Sylvester equation has a factor four
gain in squared Frobenius norm. The zero eigenspace is allowed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


theorem two_entries {s t x y w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : (s+t)*x = s*y) (hf : (s+t)*x = -(t*w)) (hz : s=0 → t=0 → x=0) :
    8*x^2 ≤ y^2 + w^2 := by
  rcases hs.eq_or_lt with h|h
  · have h0 : x = 0 := by
      rcases ht.eq_or_lt with h'|h'
      · exact hz h.symm h'.symm
      rw [← h,zero_add,zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left h'.ne'
    rw [h0]
    nlinarith [sq_nonneg y,sq_nonneg w]
  rcases ht.eq_or_lt with h'|h'
  · rw [← h',zero_mul,neg_zero,add_zero] at hf
    rw [(mul_eq_zero.mp hf).resolve_left h.ne']
    nlinarith [sq_nonneg y,sq_nonneg w]
  have hu : 4*x^2 ≤ (y-w)*x := by
    apply le_of_mul_le_mul_left _ (mul_pos h h')
    nlinarith only [mul_nonneg (sq_nonneg (s-t)) (sq_nonneg x),
      congrArg (· * (t*x)) he,congrArg (· * (s*x)) hf]
  linarith only [hu,sq_nonneg (y-2*x),sq_nonneg (w+2*x)]

variable [DecidableEq I]

theorem mass_orthogonal (h : U*Uᵀ = 1) (A : Matrix I I ℝ) :
    mass (Uᵀ*A*U) = mass A := by
  rw [mass,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc U,h,Matrix.one_mul,Matrix.mul_assoc,trace_mul_comm Uᵀ,
    Matrix.mul_assoc,Matrix.mul_assoc Aᵀ,h,Matrix.mul_one,mass]

theorem diagonal_skew {d : I → ℝ} (hn : ∀ i, 0 ≤ d i) (hs : Dᵀ = D)
    (he : A = D*diagonal d - diagonal d*D)
    (h : diagonal d * A + A * diagonal d = diagonal d * B) :
    4*mass A ≤ mass B := by
  have ha : Aᵀ = -A := by rw [he,transpose_sub,transpose_mul,transpose_mul,hs,
    diagonal_transpose,neg_sub]
  have h0 (i j) : (d i + d j) * A i j = d i * B i j := by
    have hu := congrFun (congrFun h i) j
    rw [Matrix.add_apply,diagonal_mul,mul_diagonal,diagonal_mul] at hu
    rwa [add_mul,mul_comm (d j)]
  have hb (i j) : 8*(A i j)^2 ≤ (B i j)^2 + (B j i)^2 := by
    refine two_entries (hn i) (hn j) (h0 i j) ?_ ?_
    · have hk : A j i = -A i j := congrFun (congrFun ha i) j
      rw [← h0 j i,hk,add_comm (d j),mul_neg,neg_neg]
    intro hi hj
    rw [he,Matrix.sub_apply,mul_diagonal,diagonal_mul,hi,hj,mul_zero,zero_mul,sub_zero]
  have hu := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    sum_le_sum (s := (univ : Finset I)) fun j _ => hb i j
  rw [mass_sum,mass_sum]
  simp only [← Finset.mul_sum,sum_add_distrib] at hu
  rw [sum_comm (f := fun i j => (B j i)^2)] at hu
  linarith only [hu]

theorem skew_root (hc : C.PosSemidef) (hs : Dᵀ = D)
    (h : D*(C*C) - C*C*D = C*B) : 4 * mass (D*C-C*D) ≤ mass B := by
  obtain ⟨O,d,h1,h2,hd,he⟩ := decompose hc
  let V (M : Matrix I I ℝ) := Oᵀ * M * O
  have hmul (X Y) : V (X*Y) = V X * V Y := by
    simp only [V,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc O,h1,Matrix.one_mul]
  have hsub (X Y) : V (X-Y) = V X - V Y := by
    unfold V
    rw [Matrix.mul_sub,Matrix.sub_mul]
  have hv : V C = diagonal d := by
    unfold V
    rw [he,BinaryGrowth.rebuild,← Matrix.mul_assoc,← Matrix.mul_assoc,h2,Matrix.one_mul,
      Matrix.mul_assoc,h2,Matrix.mul_one]
  have hy : (V D)ᵀ = V D := by
    unfold V
    rw [transpose_mul,transpose_mul,hs,transpose_transpose,Matrix.mul_assoc]
  let R := D*C-C*D
  have ht : V R = V D * diagonal d - diagonal d * V D := by
    unfold R
    rw [hsub,hmul,hmul,hv]
  have h0 : C*R+R*C = C*B := by
    unfold R
    rw [Matrix.mul_sub,Matrix.sub_mul,← h,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    abel
  have hh := congrArg V h0
  rw [show V (C*R+R*C) = V (C*R) + V (R*C) by
    unfold V; rw [Matrix.mul_add,Matrix.add_mul],hmul,hmul,hmul,hv] at hh
  have hm := diagonal_skew hd hy ht hh
  simpa only [V,mass_orthogonal h1] using hm

end LogRank.Angle
