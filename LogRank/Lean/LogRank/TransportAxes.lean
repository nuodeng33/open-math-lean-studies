module

public import LogRank.TraceFactor

/-! A rank-one decomposition adapted to a second positive matrix.
This finite real version of the decomposition in the proof of
Luo (6.5) works directly on zero eigenspaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

theorem on_range [DecidableEq I] (hp : P.PosSemidef) (ha : Aᵀ * A = P * P)
    (h : A * R = A) : P * R = P := by
  have hw : A * (R - 1) = 0 := by rw [Matrix.mul_sub,h,Matrix.mul_one,sub_self]
  have hz : P * (R - 1) = 0 := by
    apply vanish
    rw [transpose_mul,sym hp,Matrix.mul_assoc,← Matrix.mul_assoc P,← ha,Matrix.mul_assoc Aᵀ,
      hw,Matrix.mul_zero,Matrix.mul_zero]
  rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz

theorem balanced (hb : B.PosSemidef) (hp : P.PosSemidef)
    (he : (H*B)ᵀ * (H*B) = P * P) :
    ∃ R T : Matrix I I ℝ, R.PosSemidef ∧ T.PosSemidef ∧
       R*R = B ∧ R*T*R = P ∧ T*(R*R)*T = (H*R)ᵀ * (H*R) := by
  classical
  obtain ⟨R,hr,he'⟩ := root_exists hb
  obtain ⟨S,hs,hv,hc⟩ := inverse_range hr
  have hu : B * (S * R) = B := by rw [← he',Matrix.mul_assoc,← Matrix.mul_assoc R S,hv]
  have hj : P * (S * R) = P := on_range hp he (by rw [Matrix.mul_assoc,hu])
  have hi := congrArg Matrix.transpose hj
  rw [transpose_mul,transpose_mul,sym hp,sym hr,hs] at hi
  have ht : (S*P*S).PosSemidef := by simpa only [hs] using sandwich hp S
  have hk : H*B*S = H*R := by
    rw [← he',Matrix.mul_assoc,Matrix.mul_assoc R,hc,← Matrix.mul_assoc R,hv]
  refine ⟨R,S*P*S,hr,ht,he',?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.mul_assoc,hj]
  calc
    _ = S * (P * (S * R) * (R * S) * P) * S := by simp only [Matrix.mul_assoc]
    _ = S * (P * P) * S := by rw [hj,Matrix.mul_assoc P,hi]
    _ = _ := by
      rw [← he,← Matrix.mul_assoc,show S * (H * B)ᵀ = (H * B * S)ᵀ by rw [transpose_mul (H*B) S,hs],
        Matrix.mul_assoc,hk]

omit [Fintype J] in
theorem columns (A : Matrix I J ℝ) (i : J) :
    (Aᵀ*A) i i = A.col i ⬝ᵥ A.col i := rfl

omit [Fintype J] in
theorem act (A : Matrix I I ℝ) (U : Matrix I J ℝ) (i : J) :
    (A*U).col i = A *ᵥ U.col i := rfl

theorem diagonal_pay (A : Matrix I I ℝ) (U : Matrix I I ℝ)
    (i : I) : (Uᵀ*A*U) i i = U.col i ⬝ᵥ A *ᵥ U.col i := by
  rw [Matrix.mul_assoc]
  rfl

theorem split_axes (hb : B.PosSemidef) (hp : P.PosSemidef)
    (he : (H*B)ᵀ * (H*B) = P * P) :
    ∃ (V : Matrix I I ℝ) (s : I → ℝ), V*Vᵀ = B ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, (H *ᵥ V.col i) ⬝ᵥ (H *ᵥ V.col i) = (s i)^2 * (V.col i ⬝ᵥ V.col i)) ∧
      ∑ i, s i * (V.col i ⬝ᵥ V.col i) = P.trace := by
  classical
  obtain ⟨R,T,hr,ht,hb',hp',ht'⟩ := balanced hb hp he
  obtain ⟨O,s,ho,ho',hs,hde⟩ := decompose ht
  have hu : T * O = O * diagonal s := by
    rw [hde,BinaryGrowth.rebuild,Matrix.mul_assoc,ho',Matrix.mul_one]
  let V := R*O
  have hv : V * Vᵀ = B := by
    unfold V
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc O,ho,Matrix.one_mul,sym hr,hb']
  have hw : V * diagonal s = R*T*O := by
    rw [Matrix.mul_assoc R T,hu,← Matrix.mul_assoc]
  have hi : (V*diagonal s)*(Vᵀ) = P := by
    rw [hw,show Vᵀ = Oᵀ*R by unfold V; rw [transpose_mul,sym hr],Matrix.mul_assoc,
      ← Matrix.mul_assoc O,ho,Matrix.one_mul,hp']
  have hk : (H*V)ᵀ*(H*V) = (V*diagonal s)ᵀ*(V*diagonal s) := by
    rw [hw,show H*V = H*R*O by unfold V; rw [Matrix.mul_assoc],transpose_mul,
      transpose_mul (R*T) O,Matrix.mul_assoc Oᵀ,Matrix.mul_assoc Oᵀ,
      ← Matrix.mul_assoc (H*R)ᵀ,← Matrix.mul_assoc (R*T)ᵀ,← ht',transpose_mul,
      sym hr,sym ht]
    simp only [Matrix.mul_assoc]
  refine ⟨V,s,hv,hs,fun i => ?_,?_⟩
  · rw [← act,← columns,hk,transpose_mul,diagonal_transpose,Matrix.mul_assoc,
      diagonal_mul,← Matrix.mul_assoc Vᵀ,Matrix.mul_diagonal,← columns]
    ring
  rw [← hi,trace_mul_comm,← Matrix.mul_assoc]
  simp only [← columns,Matrix.trace,diag_apply,Matrix.mul_diagonal,mul_comm]

end LogRank.Angle
