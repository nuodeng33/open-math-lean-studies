module

public import KBorderLimit
public import BorderedAdjugate
public import NilpotentAdjugate

@[expose] public section

/-! The actual distant collocation inverse determinant, including its
evaluation at a singular leading block. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def scaledKBorder (c d : ι → ℝ) (b t : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  diagonal (distantWeights d b)*distantBlock (physicalK c) c 1 t

def borderOld (c d : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  diagonal d*(physicalK c - diagonal (fun i => t*distantV c t i))-1

def borderLast (c : ι → ℝ) (b t : ℝ) : ℝ :=
  b*(1+∑ i, distantV c t i)-1

def borderAtLast (c d : ι → ℝ) (b t : ℝ) : Matrix ι ι ℝ :=
  Matrix.scalar ι (borderLast c b t)-borderOld c d t

def borderRow (c : ι → ℝ) (t : ℝ) : Matrix Unit ι ℝ := fun _ i => distantV c t i
def borderCol (c d : ι → ℝ) (t : ℝ) : Matrix ι Unit ℝ := fun i _ => d i*distantV c t i

def borderMark (c d : ι → ℝ) (b t : ℝ) : ℝ :=
  (borderRow c t * (borderAtLast c d b t).adjugate * borderCol c d t) () ()

theorem K_border_exact_last_det (c d : ι → ℝ) (b t : ℝ)
    (hs : oneSpectrum (scaledKBorder c d b t)) :
    borderLast c b t ^ (Fintype.card ι + 1) = t*b*borderMark c d b t := by
  let y := borderLast c b t
  let M := scaledKBorder c d b t
  let A := borderAtLast c d b t
  let u := borderCol c d t
  let v := borderRow c t
  have hB : Matrix.scalar (ι ⊕ Unit) y - (M-1) =
      fromBlocks A (t • u) ((-b) • v) (0 : Matrix Unit Unit ℝ) := by
    ext i j : 1
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases h : i=j <;>
          simp [M,scaledKBorder,A,borderAtLast,borderOld,Matrix.diagonal_mul,distantWeights,
            distantBlock,Matrix.scalar,Matrix.sub_apply,h,y]
      | inr j =>
        simp [M,scaledKBorder,u,borderCol,Matrix.diagonal_mul,distantWeights,
          distantBlock,Matrix.scalar,Matrix.sub_apply]
        ring
    | inr i =>
      cases j with
      | inl j =>
        simp [M,scaledKBorder,v,borderRow,Matrix.diagonal_mul,distantWeights,
          distantBlock,Matrix.scalar,Matrix.sub_apply]
      | inr j =>
        cases i
        cases j
        simp [M,scaledKBorder,y,borderLast,Matrix.diagonal_mul,distantWeights,
          distantBlock,Matrix.scalar,Matrix.sub_apply]
  have H := congrArg (Polynomial.eval y) ((oneSpectrum_iff_shift M).mp hs)
  rw [Matrix.eval_charpoly,Polynomial.eval_pow,Polynomial.eval_X,
    Fintype.card_sum,Fintype.card_unit,hB,det_border_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply] at H
  simp only [smul_eq_mul] at H
  change y ^ (Fintype.card ι + 1) = t*b*(v*A.adjugate*u) () ()
  rw [← H,Matrix.smul_apply,smul_eq_mul]
  ring

theorem K_border_mark_limit [Nonempty ι] (c d₀ : ι → ℝ)
    (h : oneSpectrum (diagonal d₀ * physicalK c))
    {t : ℕ → ℝ} {d : ℕ → ι → ℝ} {b : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 d₀))
    (hb : Tendsto b atTop (𝓝 ((1+(Fintype.card ι : ℝ))⁻¹))) :
    Tendsto (fun k => borderMark c (d k) (b k) (t k)) atTop
      (𝓝 (∑ i, (((diagonal d₀*physicalK c-1)^(Fintype.card ι-1))*ᵥd₀) i)) := by
  have hV (i : ι) : Tendsto (fun k => distantV c (t k) i) atTop (𝓝 1) := by
    have H : ContinuousAt (fun x => distantV c x i) 0 :=
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).inv₀ (by simp)
    simpa [distantV,Function.comp_def] using H.tendsto.comp ht
  have hd' (i : ι) : Tendsto (fun k => d k i) atTop (𝓝 (d₀ i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hd
  have hy : Tendsto (fun k => borderLast c (b k) (t k)) atTop (𝓝 0) := by
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have H := (hb.mul (hOne.add (tendsto_finsetSum Finset.univ
      (fun i _ => hV i) : Tendsto (fun k => ∑ i, distantV c (t k) i) atTop (𝓝 (∑ _ : ι, (1 : ℝ)))))).sub hOne
    simpa [borderLast,Finset.sum_const,nsmul_eq_mul,inv_mul_cancel₀ (by positivity :
      (1+(Fintype.card ι : ℝ)) ≠ 0)] using H
  have hVd : Tendsto (fun k => fun i => t k * distantV c (t k) i) atTop
      (𝓝 (0 : ι → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa using ht.mul (hV i)
  have hDiag : Continuous (fun w : ι → ℝ => diagonal w) := continuous_id.matrix_diagonal
  have hMul : Continuous (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => p.1*p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hOld : Tendsto (fun k => borderOld c (d k) (t k)) atTop
      (𝓝 (diagonal d₀ * physicalK c-1)) := by
    have hh := hDiag.continuousAt.tendsto.comp hVd
    have hk : Tendsto (fun _ : ℕ => physicalK c) atTop (𝓝 (physicalK c)) := tendsto_const_nhds
    have hI : Tendsto (fun _ : ℕ => (1 : Matrix ι ι ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have H := (hMul.continuousAt.tendsto.comp
      ((hDiag.continuousAt.tendsto.comp hd).prodMk_nhds (hk.sub hh))).sub hI
    simpa [borderOld,show diagonal (0 : ι → ℝ) = 0 from Matrix.diagonal_zero] using H
  have hs : Continuous (fun y => Matrix.scalar ι y : ℝ → Matrix ι ι ℝ) := by
    unfold Matrix.scalar
    exact (continuous_pi fun _ => continuous_id).matrix_diagonal
  have hT : Tendsto (fun k => borderAtLast c (d k) (b k) (t k)) atTop
      (𝓝 (-(diagonal d₀*physicalK c-1))) := by
    simpa [borderAtLast] using (hs.continuousAt.tendsto.comp hy).sub hOld
  have hN := nilpotent_negative_adjugate (diagonal d₀*physicalK c-1) ((oneSpectrum_iff_shift _).mp h)
  have hAdj : Tendsto (fun k => (borderAtLast c (d k) (b k) (t k)).adjugate) atTop
      (𝓝 ((diagonal d₀*physicalK c-1)^(Fintype.card ι-1))) := by
    rw [← hN]
    exact (continuous_id.matrix_adjugate).continuousAt.tendsto.comp hT
  have hRow : Tendsto (fun k => borderRow c (t k)) atTop (𝓝 (Matrix.of fun (_ : Unit) (_ : ι) => (1:ℝ))) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro i
    exact hV i
  have hCol : Tendsto (fun k => borderCol c (d k) (t k)) atTop
      (𝓝 (Matrix.of fun (i : ι) (_ : Unit) => d₀ i)) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [borderCol,Matrix.of_apply,mul_one] using (hd' a).mul (hV a)
  have hMul1 : Continuous (fun p : Matrix Unit ι ℝ × Matrix ι ι ℝ => p.1*p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hMul2 : Continuous (fun p : Matrix Unit ι ℝ × Matrix ι Unit ℝ => p.1*p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have H := hMul2.continuousAt.tendsto.comp
    ((hMul1.continuousAt.tendsto.comp (hRow.prodMk_nhds hAdj)).prodMk_nhds hCol)
  have happ : Continuous (fun p : Matrix Unit Unit ℝ => p () ()) :=
    (continuous_apply ()).comp (continuous_apply ())
  have H' := happ.continuousAt.tendsto.comp H
  convert H' using 2
  all_goals try simp only [Function.comp_def,borderMark,Matrix.of_apply,Matrix.mul_apply,one_mul,Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_comm

#print axioms IE28.K_border_exact_last_det
#print axioms IE28.K_border_mark_limit

end
end IE28
