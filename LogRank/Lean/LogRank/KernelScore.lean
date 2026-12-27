module

public import LogRank.RidgePolynomial

/-!
A test for membership in a moving kernel. All equation vectors can
depend on the same real parameters. There is no requirement of a
well-conditioned basis, or a uniform pivot set across the parameters.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Ridge
open Matrix Finset MvPolynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {R ε : ℝ} {k m : ℕ}

omit [DecidableEq I] in
theorem split_orthogonal (B : Matrix I J ℝ) (u : I → ℝ) :
    ∃ v : J → ℝ, Bᵀ *ᵥ (u - B *ᵥ v) = 0 := by
  have hr : LinearMap.range (Bᵀ * B).mulVecLin = LinearMap.range Bᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    rw [finrank_range_mulVecLin,finrank_range_mulVecLin,rank_transpose_mul_self,rank_transpose]
  have hh : Bᵀ *ᵥ u ∈ LinearMap.range (Bᵀ * B).mulVecLin := by
    rw [hr]
    exact ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := hh
  refine ⟨v,?_⟩
  rw [Matrix.mulVec_sub,mulVec_mulVec,sub_eq_zero]
  exact hv.symm

def gapLoss (B : Matrix I J ℝ) (u : I → ℝ) : ℝ :=
  u ⬝ᵥ u - loss B u

def kerScore (B : Matrix I J ℝ) (u : I → ℝ) (R : ℝ) (m : ℕ) : ℝ :=
  (1 - gapLoss B u / R)^m

theorem gapLoss_nonneg (B : Matrix I J ℝ) (u : I → ℝ) : 0 ≤ gapLoss B u :=
  sub_nonneg.mpr (loss_le B u)

theorem gapLoss_le (B : Matrix I J ℝ) (u : I → ℝ) : gapLoss B u ≤ u ⬝ᵥ u :=
  sub_le_self _ (loss_nonneg _ _)

theorem kerScore_hit (B : Matrix I J ℝ) (u : I → ℝ) (hu : Bᵀ *ᵥ u = 0)
    (R : ℝ) (m : ℕ) : kerScore B u R m = 1 := by
  have hh := congrArg (fun v => v ⬝ᵥ u) (residual_eq B u)
  rw [add_dotProduct,dotProduct_comm (B *ᵥ _) u,dotProduct_mulVec,← mulVec_transpose,hu,zero_dotProduct,add_zero] at hh
  rw [kerScore,gapLoss,loss,hh,sub_self,zero_div,sub_zero,one_pow]

theorem kerScore_nonneg (B : Matrix I J ℝ) (u : I → ℝ) (hR : 0 < R)
    (hu : u ⬝ᵥ u ≤ R) (m : ℕ) : 0 ≤ kerScore B u R m :=
  pow_nonneg (sub_nonneg.mpr ((div_le_one hR).mpr ((gapLoss_le B u).trans hu))) _

theorem kerScore_reject (B : Matrix I J ℝ) (u : I → ℝ) (hR : 0 < R)
    (hu : u ⬝ᵥ u ≤ R) (hl : (k:ℝ)*R ≤ (m:ℝ)*gapLoss B u) :
    kerScore B u R m ≤ 1/(2:ℝ)^k := by
  have hx : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hm : (k:ℝ) ≤ (m:ℝ)*(gapLoss B u / R) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hR).mpr hl
  have hh : gapLoss B u/R ≤ 1 := (div_le_one hR).mpr ((gapLoss_le B u).trans hu)
  calc
    _ ≤ (Real.exp (-(gapLoss B u/R)))^m := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr hh)
      linarith [Real.add_one_le_exp (-(gapLoss B u/R))]
    _ ≤ Real.exp (-(k:ℝ)) := by
      rw [← Real.exp_natCast_mul,mul_neg]
      exact Real.exp_monotone (neg_le_neg hm)
    _ ≤ _ := by
      rw [Real.exp_neg,one_div]
      apply inv_anti₀ (by positivity)
      convert pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2) hx k using 1
      rw [← Real.exp_natCast_mul,mul_one]

/-- The term with inverse scale controls the regularization error.
No scale bound will appear in a dimension estimate. -/
theorem gapLoss_coord (B : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ)
    (hv : Bᵀ *ᵥ (u - B *ᵥ v) = 0) {t : ℝ} (ht : 0 < t) (i : I) :
    ((B *ᵥ v) i)^2 ≤ gapLoss (t • B) u + (v ⬝ᵥ v)/(t*t) := by
  have hh := least_squares (t • B) u (t⁻¹ • v)
  rw [smul_mulVec,mulVec_smul,smul_inv_smul₀ ht.ne',smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at hh
  have ho : (u - B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,hv,zero_dotProduct]
  have hvv : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ u - (u - B *ᵥ v) ⬝ᵥ (u - B *ᵥ v) := by
    rw [sub_dotProduct] at ho
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (B *ᵥ v) u]
    linarith
  have hx : ((B *ᵥ v) i)^2 ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [sq]
    exact single_le_sum (f := fun j => (B *ᵥ v) j * (B *ᵥ v) j)
      (fun _ _ => mul_self_nonneg _) (mem_univ _)
  unfold gapLoss
  rw [div_eq_mul_inv,mul_inv]
  linarith

variable {Z T : Type} [Fintype Z] [Fintype T]

/-- A single rescaling works on a whole finite list, including the pairs
on which a parameter setting is used to test other input rows. -/
theorem kerScore_scale (B : Z → Matrix I J ℝ) (u : T → I → ℝ)
    (hR : 0 < R) (hu : ∀ y, u y ⬝ᵥ u y ≤ R) (he : 0 < ε)
    (hm : 2*(k:ℝ)*R ≤ (m:ℝ)*ε^2) :
    ∃ t : ℝ, 0 < t ∧ ∀ z y, 1/(2:ℝ)^k < kerScore (t • B z) (u y) R m →
      ∃ w : I → ℝ, (B z)ᵀ *ᵥ w = 0 ∧ ∀ i, |u y i - w i| < ε := by
  choose v hv using fun z y => split_orthogonal (B z) (u y)
  let a (p : Z × T) := (v p.1 p.2 ⬝ᵥ v p.1 p.2)/(ε^2/2)
  have ha (p : Z × T) : 0 ≤ a p := div_nonneg (self_nonneg _) (by positivity)
  let t := 1 + ∑ p, a p
  have ht : 1 ≤ t := le_add_of_nonneg_right (sum_nonneg fun p _ => ha p)
  have ht' := zero_lt_one.trans_le ht
  refine ⟨t,ht',fun z y hy => ⟨u y - B z *ᵥ v z y,hv z y,fun i => ?_⟩⟩
  have hg : gapLoss (t • B z) (u y) < ε^2/2 := by
    by_contra! h
    apply hy.not_ge
    apply kerScore_reject _ _ hR (hu y)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hp : a (z,y) ≤ t*t :=
    (single_le_sum (f := a) (fun i _ => ha i) (mem_univ _)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right ht'.le ht))
  have he' : (v z y ⬝ᵥ v z y)/(t*t) ≤ ε^2/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hp
  rw [Pi.sub_apply,sub_sub_cancel]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [sq_abs]
  exact (gapLoss_coord (B z) (u y) (v z y) (hv z y) ht' i).trans_lt (by linarith)

variable {ι : Type} [Fintype ι] {d : ℕ}

omit [Fintype T] [Fintype Z] [Fintype ι] in
/-- There is a single scaling per parameter setting, independent
of the target. No rank assumption is made on the equations. -/
theorem kerScore_expression (B : Matrix I J (MvPolynomial ι ℝ)) (x : Z → ι → ℝ)
    (u : T → I → ℝ) (R : ℝ) (m : ℕ) (hd : ∀ i j, (B i j).totalDegree ≤ d) :
    ∃ (c : Z → ℝ) (L : T → MvPolynomial ι ℝ),
      (∀ y, (L y).totalDegree ≤ m*(Fintype.card I*(2*d))) ∧
      ∀ z y, kerScore (dictionary B (x z)) (u y) R m = c z * eval (x z) (L y) := by
  let D := (gram B).det
  let P (y : T) := C (2 - (u y ⬝ᵥ u y)/R) * D - numerator B (u y) R
  have hp (y : T) : (P y).totalDegree ≤ Fintype.card I * (2*d) := by
    unfold P
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    swap
    · rw [← neg_one_mul,← (show C (-1 : ℝ) = (-1 : MvPolynomial ι ℝ) by simp)]
      exact (totalDegree_mul _ _).trans
        (by rw [totalDegree_C,zero_add]; exact numerator_degree _ _ _ hd)
    exact (totalDegree_mul _ _).trans
      (by rw [totalDegree_C,zero_add]; exact degree_det _ (gram_degree _ hd))
  refine ⟨fun z => (gram (dictionary B (x z))).det⁻¹ ^ m,fun y => (P y)^m,
    fun y => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hp y)),?_⟩
  intro z y
  have hh : (gram (dictionary B (x z))).det⁻¹ * eval (x z) D = 1 := by
    unfold D
    rw [RingHom.map_det,eval_gram]
    exact inv_mul_cancel₀ (gram_pos _).ne'
  rw [kerScore,gapLoss,map_pow,← mul_pow]
  congr 1
  unfold P
  rw [map_sub,map_mul,MvPolynomial.eval_C,mul_sub,eval_numerator,mul_left_comm,hh]
  ring

omit [Fintype T] in
/-- The degree uses the ambient dimension, independently of the number
of equations. The determinant denominator is common to all targets. -/
theorem kerScore_rank (B : Matrix I J (MvPolynomial ι ℝ)) (x : Z → ι → ℝ)
    (u : T → I → ℝ) (R : ℝ) (m : ℕ) (hd : ∀ i j, (B i j).totalDegree ≤ d) :
    (Matrix.of fun z y => kerScore (dictionary B (x z)) (u y) R m).rank ≤
      (m*(Fintype.card I*(2*d))+1)^Fintype.card ι := by
  obtain ⟨c,L,hp,he⟩ := kerScore_expression B x u R m hd
  exact Scores.rank_evaluation _ x c L (fun y i =>
    (degreeOf_le_totalDegree _ i).trans (hp y)) he

end LogRank.Ridge
