module

public import TR03.GaussRotate

/-! Complementary orthogonal column projections mix two independent
standard Gaussian matrices into a new standard Gaussian matrix. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Gauss
open Matrix MeasureTheory ProbabilityTheory
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

theorem paired :
    MeasurePreserving (fun z : Matrix ι α ℝ × Matrix ι β ℝ => fromCols z.1 z.2)
      ((law ι α).prod (law ι β)) (law ι (α ⊕ β)) := by
  have hf : Measurable (fun z : Matrix ι α ℝ × Matrix ι β ℝ => fromCols z.1 z.2) := by
    refine Measurable.of_eval_matrix _ ?_
    intro i j
    cases j with
    | inl _ => exact measurable_fst.eval_matrix
    | inr _ => exact measurable_snd.eval_matrix
  refine ⟨hf,?_⟩
  have hs := splitSumCols (ι := ι) (α := α) (β := β)
  rw [← hs.map_eq,Measure.map_map hf hs.measurable]
  have he : (fun z : Matrix ι α ℝ × Matrix ι β ℝ => fromCols z.1 z.2) ∘
      (fun G : Matrix ι (α ⊕ β) ℝ => (G.submatrix id Sum.inl, G.submatrix id Sum.inr))
      = id := funext fun G => Matrix.fromCols_toCols G
  rw [he,Measure.map_id]

theorem mix [DecidableEq κ] (P Q : Sq κ)
    (hp : Pᵀ = P) (hp' : P * P = P) (hq : Q = 1 - P) :
    MeasurePreserving (fun z : Matrix ι κ ℝ × Matrix ι κ ℝ => z.1 * P + z.2 * Q)
      ((law ι κ).prod (law ι κ)) (law ι κ) := by
  have hqt : Qᵀ = Q := by rw [hq,Matrix.transpose_sub,Matrix.transpose_one,hp]
  have hpq : P * Q = 0 := by rw [hq,Matrix.mul_sub,Matrix.mul_one,hp',sub_self]
  have hqp : Q * P = 0 := by rw [hq,Matrix.sub_mul,Matrix.one_mul,hp',sub_self]
  have hqq : Q * Q = Q := by nth_rw 2 [hq];rw [Matrix.mul_sub,Matrix.mul_one,hqp,sub_zero]
  have hpp : P + Q = 1 := by rw [hq,add_sub_cancel]
  let A := fromRows P Q
  let B := fromRows Q P
  have hsym : (fromCols A B)ᵀ = fromCols A B := by
    unfold A B
    rw [fromCols_fromRows_eq_fromBlocks,fromBlocks_transpose,hp,hqt]
  have hs : fromCols A B * fromCols A B = 1 := by
    unfold A B
    rw [fromCols_fromRows_eq_fromBlocks,fromBlocks_multiply,hp',hqq,hpp,hpq,hqp,zero_add,
      add_comm Q P,hpp,fromBlocks_one]
  have hh := (measurePreserving_fst.comp
    (splitCols (ι := ι) A B (by rw [hsym,hs]) (by rw [hsym,hs]))).comp paired
  simpa only [Function.comp_def,A,fromCols_mul_fromRows] using hh

end TR03.Gauss
