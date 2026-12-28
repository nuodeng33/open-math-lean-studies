module

public import LogRank.FastInvPoly

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {N : ℕ} {d : ℝ}

def applyC (A : Matrix I J ℝ) (x : J → ℂ) (i : I) := ∑ j, (A i j:ℂ) * x j

def ce (x : I → ℂ) := ∑ i, Complex.normSq (x i)

def ct (x : I → ℂ) (y : J → ℂ) (p : I × J) := x p.1 * y p.2

theorem ce_sum (x : I → ℂ) : ce x = en (fun i => (x i).re) + en (fun i => (x i).im) := by
  simp only [ce,en,dotProduct,Complex.normSq_apply,sum_add_distrib]

theorem ce_ct (x : I → ℂ) (y : J → ℂ) : ce (ct x y) = ce x * ce y := by
  simp only [ce,ct,Fintype.sum_prod_type,map_mul,sum_mul_sum]

omit [Fintype I] in
theorem applyC_re (A : Matrix I J ℝ) (x : J → ℂ) :
    (fun i => (applyC A x i).re) = A *ᵥ (fun j => (x j).re) := by
  funext i
  simp [applyC,mulVec,dotProduct,Complex.re_sum]

omit [Fintype I] in
theorem applyC_im (A : Matrix I J ℝ) (x : J → ℂ) :
    (fun i => (applyC A x i).im) = A *ᵥ (fun j => (x j).im) := by
  funext i
  simp [applyC,mulVec,dotProduct,Complex.im_sum]

theorem complex_cost {A : Matrix I J ℝ} (h : Cost A d) (x : J → ℂ) :
    ce (applyC A x) ≤ d * ce x := by
  rw [ce_sum,applyC_re,applyC_im,ce_sum x,mul_add]
  exact add_le_add (h _) (h _)

theorem complex_pairs {A : Matrix I (J × K) ℝ} (h : PairCost A d) (x : J → ℂ) (y : K → ℂ) :
    ce (applyC A (ct x y)) ≤ 2*d * ce (ct x y) := by
  let a := fun j => (x j).re
  let b := fun j => (x j).im
  let c := fun j => (y j).re
  let e := fun j => (y j).im
  have hr : (fun i => (ct x y i).re) = Moment.tens a c - Moment.tens b e := by
    funext i
    exact Complex.mul_re _ _
  have hi : (fun i => (ct x y i).im) = Moment.tens a e + Moment.tens b c := by
    funext i
    exact Complex.mul_im _ _
  rw [ce_sum,applyC_re,applyC_im,hr,hi,mulVec_sub,mulVec_add,ce_ct,ce_sum x,ce_sum y]
  refine (add_le_add (en_diff _ _) (en_add _ _)).trans ?_
  have hh (u : J → ℝ) (v : K → ℝ) := h u v
  simp only [en_pair] at hh
  change _ ≤ 2*d*((en a + en b)*(en c + en e))
  linarith only [hh a c,hh b e,hh a e,hh b c]

omit [Fintype I] in
theorem applyC_sub (A B : Matrix I J ℝ) (x : J → ℂ) :
    applyC (A-B) x = applyC A x - applyC B x := by
  ext i : 1
  simp only [applyC,Matrix.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib,Pi.sub_apply]

omit [Fintype I] in
theorem applyC_comp (A : Matrix I J ℝ) (B : Matrix J K ℝ) (x : K → ℂ) :
    applyC (A*B) x = applyC A (applyC B x) := by
  funext i
  simp only [applyC,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Fintype I] in
theorem applyC_smul (A : Matrix I J ℝ) (x : J → ℂ) (c : ℂ) (i : I) :
    applyC A (fun j => c * x j) i = c * applyC A x i := by
  simp only [applyC,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem vsq_ce (X : J → (I → ℂ) → ℂ) :
    vsq N X = ∑ g : Nodes I N, prob g * ce (fun j => X j (coord g)) := by
  simp only [vsq,sqMean,ce,mul_sum]
  rw [sum_comm]

theorem vsq_nn (X : J → (I → ℂ) → ℂ) : 0 ≤ vsq N X :=
  sum_nonneg fun _ _ => sqMean_nn _

theorem vsq_cost {A : Matrix K J ℝ} (h : Cost A d) (X : J → (I → ℂ) → ℂ) :
    vsq N (fun i g => applyC A (fun j => X j g) i) ≤ d * vsq N X := by
  rw [vsq_ce,vsq_ce,mul_sum]
  exact sum_le_sum fun g _ => (mul_le_mul_of_nonneg_left (complex_cost h _) (prob_nn _)).trans_eq
    (mul_left_comm _ _ _)

end LogRank.Square.Fast
