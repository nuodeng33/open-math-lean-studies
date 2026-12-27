module

public import LogRank.RidgeScore
public import LogRank.ScorePolynomial

/-! A degree bound for the regularized tests, including the denominator.
There is no conditioning or nonsingularity assumption on the dictionary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Ridge
open Matrix Finset MvPolynomial

variable {ι I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {d m : ℕ}

theorem degree_det (A : Matrix I I (MvPolynomial ι ℝ))
    (h : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card I * d := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  have hz : (↑(↑(Equiv.Perm.sign σ):ℤ) : MvPolynomial ι ℝ).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ),totalDegree_C]
  rw [hz,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply (sum_le_sum (fun i _ => h (σ i) i)).trans
  rw [sum_const,card_univ,smul_eq_mul]

def dictionary (B : Matrix I J (MvPolynomial ι ℝ)) (x : ι → ℝ) : Matrix I J ℝ :=
  B.map (eval x)

def numerator (B : Matrix I J (MvPolynomial ι ℝ)) (u : I → ℝ) (R : ℝ) : MvPolynomial ι ℝ :=
  (gram B).det + ∑ i, C (-(u i)/R) * ((gram B).updateCol i (fun j => C (u j))).det

omit [Fintype I] in
theorem gram_degree (B : Matrix I J (MvPolynomial ι ℝ))
    (h : ∀ i j, (B i j).totalDegree ≤ d) (i j : I) :
    ((gram B) i j).totalDegree ≤ 2*d := by
  rw [gram,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply]
  apply (totalDegree_add _ _).trans
  apply max_le
  · split <;> simp
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul _ _).trans
  rw [transpose_apply,two_mul]
  exact Nat.add_le_add (h _ _) (h _ _)

theorem numerator_degree (B : Matrix I J (MvPolynomial ι ℝ)) (u : I → ℝ) (R : ℝ)
    (h : ∀ i j, (B i j).totalDegree ≤ d) :
    (numerator B u R).totalDegree ≤ Fintype.card I * (2*d) := by
  refine (totalDegree_add _ _).trans (max_le (degree_det _ (gram_degree B h)) ?_)
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply degree_det
  intro j k
  rw [Matrix.updateCol_apply]
  split
  · simp
  exact gram_degree B h j k

theorem eval_gram (B : Matrix I J (MvPolynomial ι ℝ)) (x : ι → ℝ) :
    (eval x).mapMatrix (gram B) = gram (dictionary B x) := by
  ext i j
  simp [gram,dictionary,Matrix.mul_apply,Matrix.one_apply,apply_ite]

theorem eval_replaced (B : Matrix I J (MvPolynomial ι ℝ)) (u : I → ℝ)
    (x : ι → ℝ) (i : I) :
    eval x ((gram B).updateCol i (fun j => C (u j))).det =
      (gram (dictionary B x)).cramer u i := by
  rw [Matrix.cramer_apply,RingHom.map_det,← eval_gram B x]
  congr 1
  ext j k
  by_cases h : k = i <;> simp [h]

theorem eval_numerator (B : Matrix I J (MvPolynomial ι ℝ)) (u : I → ℝ)
    (R : ℝ) (x : ι → ℝ) :
    (gram (dictionary B x)).det⁻¹ * eval x (numerator B u R) =
      1-loss (dictionary B x) u / R := by
  let A := gram (dictionary B x)
  have hd : A.det ≠ 0 := (gram_pos _).ne'
  rw [numerator,map_add,map_sum,RingHom.map_det,eval_gram,mul_add,inv_mul_cancel₀ hd]
  simp_rw [map_mul,MvPolynomial.eval_C,eval_replaced]
  rw [loss,residual,smul_dotProduct,smul_eq_mul,sub_eq_add_neg,div_eq_mul_inv]
  congr 1
  unfold dotProduct
  rw [mul_sum,mul_sum,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem scaled_dictionary (B : Matrix I J (MvPolynomial ι ℝ)) (t : ℝ) (x : ι → ℝ) :
    dictionary ((C t : MvPolynomial ι ℝ) • B) x = t • dictionary B x := by
  ext i j
  simp [dictionary]

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem scaled_degree (B : Matrix I J (MvPolynomial ι ℝ)) (t : ℝ)
    (hd : ∀ i j, (B i j).totalDegree ≤ d) :
    ∀ i j, (((C t : MvPolynomial ι ℝ) • B) i j).totalDegree ≤ d := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hd i j)

variable {Z T : Type} [Fintype Z] [Fintype ι] {n : ℕ}

/-- Even a different dictionary and target map at every position is
allowed. The assignment x can depend arbitrarily on the entire tuple. -/
theorem score_rank (u : Fin n → T → I → ℝ)
    (B : Fin n → Matrix I J (MvPolynomial ι ℝ))
    (x : Z → ι → ℝ) (R : ℝ) (m : ℕ)
    (hd : ∀ i j l, (B i j l).totalDegree ≤ d) :
    (Scores.batch (fun z i y => score (dictionary (B i) (x z)) (u i y) R m)).rank ≤
      (n*(m*(Fintype.card I*(2*d)))+1)^Fintype.card ι := by
  apply Scores.batch_rank_total _ x
    (fun z i => (gram (dictionary (B i) (x z))).det⁻¹ ^ m)
    (fun i y => (numerator (B i) (u i y) R)^m)
  · intro i y
    exact (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (numerator_degree _ _ _ (hd i)))
  intro z i y
  rw [map_pow,← mul_pow,eval_numerator,score]

end LogRank.Ridge
