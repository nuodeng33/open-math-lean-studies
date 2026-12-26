import DivisionRec
namespace MF01.General
open Polynomial
noncomputable section

/-- Formula (4) descending coefficient recovery, globally defined without
a choice of root. The leading term X^n is fixed. -/
def squareRootSteps (F:P) (n:ℕ) : ℕ→P→P
  | 0,Q => Q
  | m+1,Q =>
    let b := (F.coeff (n+m)-(Q^2).coeff (n+m))/2
    squareRootSteps F n m (Q+monomial m b)

def squareRootRec (F:P) (n:ℕ) : P := squareRootSteps F n n (X^n)

theorem squareRootSteps_exact (F Q:P) (n:ℕ)
    (hrem:∀ j≥n,F.coeff j=(Q^2).coeff j)
    (m:ℕ) (hm:m≤n) (cur:P) (hcur:cur.natDegree≤n) (hc:cur.coeff n=1)
    (hmatch:∀ j≥m,cur.coeff j=Q.coeff j) :
    squareRootSteps F n m cur=Q := by
  induction m generalizing cur with
  | zero =>
    rw [squareRootSteps]
    ext j
    exact hmatch j (by omega)
  | succ m ih =>
    let D := Q-cur
    have hD : D.natDegree≤m := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      unfold D
      rw [coeff_sub,hmatch i (by omega),sub_self]
    have hcurD : (cur*D).coeff (n+m)=D.coeff m := by
      rw [coeff_mul_add_eq_of_natDegree_le hcur hD,hc,one_mul]
    have hDsq : (D^2).coeff (n+m)=0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow]
      omega
    have hsq : Q^2-cur^2=C 2*(cur*D)+D^2 := by
      unfold D
      rw [C_ofNat]
      ring
    have hcoef := congrArg (fun P:P=>P.coeff (n+m)) hsq
    simp only [coeff_sub,coeff_add,coeff_C_mul,hcurD,hDsq,add_zero] at hcoef
    have hb : (F.coeff (n+m)-(cur^2).coeff (n+m))/2 = D.coeff m := by
      rw [hrem _ (by omega)]
      linarith
    rw [squareRootSteps]
    dsimp only
    rw [hb]
    apply ih (by omega)
    · rw [← max_eq_left (show m≤n by omega)]
      exact (natDegree_add_le _ _).trans (max_le_max hcur (natDegree_monomial_le _))
    · rw [coeff_add,coeff_monomial]
      simp [show m≠n by omega,hc]
    · intro j hj
      rw [coeff_add,coeff_monomial]
      by_cases he:j=m
      · subst j
        simp [D]
      · have hne : j≠m := he
        simp only [Finsupp.single_apply,hne,ite_false,add_zero]
        exact hmatch j (by omega)

theorem squareRootRec_exact (F Q:P) (n:ℕ) (hQ:Q.Monic) (hd:Q.natDegree=n)
    (hrem:(F-Q^2).natDegree<n) : squareRootRec F n=Q := by
  unfold squareRootRec
  apply squareRootSteps_exact F Q n (fun j hj=>sub_eq_zero.mp (by
    rw [← coeff_sub]
    exact coeff_eq_zero_of_natDegree_lt (hrem.trans_le hj))) n le_rfl
  · simp
  · simp [coeff_X_pow]
  · intro j hj
    by_cases he:j=n
    · subst j
      rw [← hd,hQ.coeff_natDegree,hd,coeff_X_pow]
      simp
    · have hlt : Q.natDegree<j := by omega
      rw [coeff_eq_zero_of_natDegree_lt hlt,coeff_X_pow]
      simp [he]

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

theorem squareRootSteps_smooth {F Q:P₀→P} (hF:CoeffSmooth F) (hQ:CoeffSmooth Q) (n m:ℕ) :
    CoeffSmooth (fun p=>squareRootSteps (F p) n m (Q p)) := by
  induction m generalizing Q with
  | zero => exact hQ
  | succ m ih =>
    have hb : ContDiff ℝ 1 (fun p=>(F p).coeff (n+m) - (Q p^2).coeff (n+m)) :=
      (hF _).sub (coeffSmooth_pow hQ 2 _)
    have hb' : ContDiff ℝ 1 (fun p=>((F p).coeff (n+m) - (Q p^2).coeff (n+m))/2) := hb.div_const 2
    simp only [squareRootSteps]
    exact ih (coeffSmooth_add hQ (monomial_smooth m hb'))

theorem squareRootRec_smooth {F:P₀→P} (hF:CoeffSmooth F) (n:ℕ) :
    CoeffSmooth (fun p=>squareRootRec (F p) n) :=
  squareRootSteps_smooth hF (coeffSmooth_const (X^n)) n n

#print axioms squareRootRec_exact
#print axioms squareRootRec_smooth
end
end MF01.General
