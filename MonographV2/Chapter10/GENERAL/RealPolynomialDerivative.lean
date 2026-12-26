import ActualPerturbation
import RegularLevelCover
namespace MF01.General
open MvPolynomial
noncomputable section
abbrev R3 := Fin 3 → ℝ
def e (j:Fin 3) : R3 := Pi.single j 1

theorem eval_contDiff (p:Q) : ContDiff ℝ 1 (fun x : R3 => eval x p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const : ContDiff ℝ 1 (fun _ : R3 => a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    simpa only [map_mul,eval_X] using hp.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j)

theorem eval_line_deriv (p:Q) (x:R3) (j:Fin 3) :
    HasDerivAt (fun t : ℝ => eval (x + t • e j) p) (eval x (pderiv j p)) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C,pderiv_C,map_zero] using hasDerivAt_const (0:ℝ) a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    have hi : HasDerivAt (fun t : ℝ => (x+t • e j) i) (e j i) 0 := by
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_add,id_eq,one_mul] using
        (hasDerivAt_const (0:ℝ) (x i)).fun_add ((hasDerivAt_id (0:ℝ)).mul_const (e j i))
    have H := hp.fun_mul hi
    by_cases he : i=j <;> simp [pderiv_X,e,he,add_comm,mul_comm] at H ⊢ <;> exact H

theorem pderiv_real (p:Q) (x:R3) (j:Fin 3) :
    fderiv ℝ (fun x:R3 => eval x p) x (e j) = eval x (pderiv j p) := by
  have hd := (eval_contDiff p).differentiable one_ne_zero x
  have hline : HasDerivAt (fun t : ℝ => x+t • e j) (e j) 0 := by
    simpa only [zero_add,id_eq,one_smul] using (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id (0:ℝ)).smul_const (e j))
  have hreal := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
  exact hreal.unique (eval_line_deriv p x j)

/-- At a zero determinant, one of three successive equations has a nonzero
real coordinate derivative. All lower-coordinate and earlier-flag values
may vary, since mixed_det is uniform in the affine perturbation. -/
theorem singular_three_strata (A B Cc:ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (v x:R3)
    (h : eval x (affineJac A B Cc L v).det=0) :
    let J := (affineJac A B Cc L v).det
    (eval x J = 0 ∧ fderiv ℝ (fun y:R3 => eval y J) x (e 0) ≠ 0) ∨
    (eval x (pderiv 0 J)=0 ∧ fderiv ℝ (fun y:R3 => eval y (pderiv 0 J)) x (e 1) ≠ 0) ∨
    (eval x (pderiv 1 (pderiv 0 J))=0 ∧
      fderiv ℝ (fun y:R3 => eval y (pderiv 1 (pderiv 0 J))) x (e 2) ≠ 0) := by
  dsimp only
  simp only [pderiv_real,mixed_det,eval_C]
  by_cases h0 : eval x (pderiv 0 (affineJac A B Cc L v).det)=0
  · by_cases h1 : eval x (pderiv 1 (pderiv 0 (affineJac A B Cc L v).det))=0
    · exact Or.inr (Or.inr ⟨h1,by norm_num⟩)
    · exact Or.inr (Or.inl ⟨h0,h1⟩)
  · exact Or.inl ⟨h,h0⟩

#print axioms pderiv_real
#print axioms singular_three_strata
end
end MF01.General
