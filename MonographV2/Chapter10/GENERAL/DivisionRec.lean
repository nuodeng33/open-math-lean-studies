import EquationSeven
namespace MF01.General
open Polynomial
noncomputable section

/-- Fixed-length division by a monic polynomial, with no branching on
coefficient values. This is a globally smooth coefficient formula. -/
def quotientSteps (Y:P) (n:ℕ) : ℕ→P→P
  | 0,_ => 0
  | m+1,R =>
      let t := monomial m (R.coeff (n+m))
      t+quotientSteps Y n m (R-Y*t)

theorem division_cancel_top (Y R:P) (n m:ℕ) (hY:Y.Monic) (hd:Y.natDegree=n)
    (hR:R.natDegree<n+m+1) (hn:0<n) :
    (R-Y*monomial m (R.coeff (n+m))).natDegree<n+m := by
  have hM : (Y*monomial m (R.coeff (n+m))).natDegree≤n+m :=
    natDegree_mul_le.trans (by rw [hd]; exact Nat.add_le_add_left (natDegree_monomial_le _) _)
  have hS : (R-Y*monomial m (R.coeff (n+m))).natDegree≤n+m :=
    (natDegree_sub_le _ _).trans (max_le (by omega) hM)
  have htop : (R-Y*monomial m (R.coeff (n+m))).coeff (n+m)=0 := by
    rw [coeff_sub,coeff_mul_monomial]
    have hcoeff : Y.coeff n=1 := by rw [← hd,hY.coeff_natDegree]
    simp [hcoeff]
  apply lt_of_le_of_ne hS
  intro he
  have hpos : 0<n+m := by omega
  have hne : R-Y*monomial m (R.coeff (n+m))≠0 := by
    intro hz
    rw [hz,natDegree_zero] at he
    omega
  apply hne
  apply leadingCoeff_eq_zero.mp
  rw [← coeff_natDegree,he,htop]

theorem quotientSteps_exact (Y:P) (n:ℕ) (hY:Y.Monic) (hd:Y.natDegree=n) (hn:0<n)
    (m:ℕ) (R:P) (hR:R.natDegree<n+m) : quotientSteps Y n m R=R /ₘ Y := by
  induction m generalizing R with
  | zero =>
    rw [quotientSteps]
    symm
    apply (divByMonic_eq_zero_iff hY).mpr
    apply degree_lt_degree
    omega
  | succ m ih =>
    rw [quotientSteps]
    dsimp only
    rw [ih _ (division_cancel_top Y R n m hY hd (by omega) hn)]
    rw [sub_divByMonic,mul_divByMonic_cancel_left _ hY]
    abel

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

theorem monomial_smooth (j:ℕ) {a:P₀→ℝ} (ha:ContDiff ℝ 1 a) :
    CoeffSmooth (fun p=>monomial j (a p)) := by
  intro n
  by_cases hn:n=j
  · subst n
    simpa using ha
  · simp [coeff_monomial,hn]
    exact contDiff_const

theorem quotientSteps_smooth {Y R:P₀→P} (hY:CoeffSmooth Y) (hR:CoeffSmooth R) (n m:ℕ) :
    CoeffSmooth (fun p=>quotientSteps (Y p) n m (R p)) := by
  induction m generalizing R with
  | zero => simpa only [quotientSteps] using (coeffSmooth_const (P₀:=P₀) 0)
  | succ m ih =>
    let t := fun p => monomial m ((R p).coeff (n+m))
    have ht := monomial_smooth m (hR (n+m))
    have hR' : CoeffSmooth (fun p => R p - Y p*t p) := coeffSmooth_sub hR (coeffSmooth_mul hY ht)
    simp only [quotientSteps]
    exact coeffSmooth_add ht (ih hR')

def recoverTSteps (Y R:P) (n m:ℕ) : P :=
  let q := quotientSteps Y n m (C (-(1/2):ℝ)*R)
  q-C (q.coeff 0)

theorem recoverTSteps_eq (Y R:P) (n m:ℕ) (hY:Y.Monic) (hd:Y.natDegree=n) (hn:0<n)
    (hR:R.natDegree<n+m) : recoverTSteps Y R n m=recoverT Y R := by
  unfold recoverTSteps recoverT
  rw [quotientSteps_exact Y n hY hd hn m _ (natDegree_mul_le.trans_lt (by simpa using hR))]

theorem recoverTSteps_smooth {Y R:P₀→P} (hY:CoeffSmooth Y) (hR:CoeffSmooth R) (n m:ℕ) :
    CoeffSmooth (fun p=>recoverTSteps (Y p) (R p) n m) := by
  have hq := quotientSteps_smooth hY (coeffSmooth_mul (coeffSmooth_const (P₀:=P₀) (C (-(1/2):ℝ))) hR) n m
  exact coeffSmooth_sub hq (coeffSmooth_C (hq 0))

#print axioms quotientSteps_exact
#print axioms recoverTSteps_eq
#print axioms recoverTSteps_smooth
end
end MF01.General
