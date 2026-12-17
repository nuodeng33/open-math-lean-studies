module

public import Batteries.Tactic.OpenPrivate
public import O5QuadraticRealization
public import MAISSelectionEnergy

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight coordinate)

/-! The true quadratic-activation cross-entropy and its Euclidean gradient.
The nonlinear part has a global quadratic coordinate bound; the supremum
norm below is only used for estimates, not for defining the gradient. -/
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy Finset
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
variable [DecidableEq I]

def quadraticObjective (rate : ℝ) (p : Params I G) : ℝ :=
  tableMean (fun a b => crossEntropy (quadraticLogits p a b) (a*b)) + rate * normSq p

def quadraticDLogits (p d : Params I G) (a b c : G) : ℝ :=
  ∑ i, (2*(p.1 i a+p.2.1 i b)*(d.1 i a+d.2.1 i b)*p.2.2 i c +
    (p.1 i a+p.2.1 i b)^2*d.2.2 i c)

def softmaxQ (z : G → ℝ) (c : G) : ℝ :=
  Real.exp (z c) / (∑ j, Real.exp (z j))

omit [DecidableEq G] in
theorem softmaxQ_nonneg (z : G → ℝ) (c : G) : 0 ≤ softmaxQ z c := by
  unfold softmaxQ
  positivity

omit [DecidableEq G] in
theorem softmaxQ_sum (z : G → ℝ) : ∑ c, softmaxQ z c = 1 := by
  simp only [softmaxQ,← sum_div]
  exact div_self ((sum_pos (fun c _ => Real.exp_pos (z c)) univ_nonempty).ne')

def quadraticDataPartial (p d : Params I G) : ℝ :=
  tableMean (fun a b =>
    (∑ c, softmaxQ (quadraticLogits p a b) c * quadraticDLogits p d a b c) -
      quadraticDLogits p d a b (a*b))

def coordU (i : I) (a : G) : Params I G :=
  (fun j c => if j=i ∧ c=a then 1 else 0,0,0)
def coordV (i : I) (a : G) : Params I G :=
  (0,fun j c => if j=i ∧ c=a then 1 else 0,0)
def coordW (i : I) (a : G) : Params I G :=
  (0,0,fun j c => if j=i ∧ c=a then 1 else 0)

def quadraticR (p : Params I G) : Params I G :=
  (fun i a => quadraticDataPartial p (coordU i a),
    fun i a => quadraticDataPartial p (coordV i a),
    fun i a => quadraticDataPartial p (coordW i a))

omit [Group G] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem hasDerivAt_qLogits (p d : Params I G) (a b c : G) :
    HasDerivAt (fun s : ℝ => quadraticLogits (p+s • d) a b c)
      (quadraticDLogits p d a b c) 0 := by
  have hl (x y : ℝ) : HasDerivAt (fun s : ℝ => x+s*y) y 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const y).const_add x
  unfold quadraticLogits quadraticDLogits
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hl (p.1 i a) (d.1 i a)).fun_add (hl (p.2.1 i b) (d.2.1 i b))).fun_pow 2).fun_mul
    (hl (p.2.2 i c) (d.2.2 i c))
  simpa [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul] using h

omit [DecidableEq I] [DecidableEq G] in
theorem hasDerivAt_qCE (p d : Params I G) (a b : G) :
    HasDerivAt (fun s : ℝ => crossEntropy (quadraticLogits (p+s • d) a b) (a*b))
      ((∑ c, softmaxQ (quadraticLogits p a b) c * quadraticDLogits p d a b c) -
        quadraticDLogits p d a b (a*b)) 0 := by
  have hd (c : G) := (hasDerivAt_qLogits p d a b c).exp
  have hS := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hd c)
  have hpos : 0 < ∑ c, Real.exp (quadraticLogits (p+(0:ℝ) • d) a b c) :=
    sum_pos (fun c _ => Real.exp_pos _) univ_nonempty
  convert (hS.log hpos.ne').sub (hasDerivAt_qLogits p d a b (a*b)) using 1
  all_goals first
    | exact funext (fun _ => rfl)
    | simp only [softmaxQ,zero_smul,add_zero]
      congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c _
      ring

omit [Group G] [DecidableEq I] [DecidableEq G] in
private theorem hasDerivAt_qPenalty (p d : Params I G) :
    HasDerivAt (fun s : ℝ => normSq (p+s • d)) (2*euclideanCovector p d) 0 := by
  have hd : HasDerivAt (fun s : ℝ => p+s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  simpa only [zero_smul, add_zero, MAIS.SelectionNormalizedFlow.euclideanCovector_symm d p]
    using MAIS.SelectionRadialFlow.hasDerivAt_normSq hd

omit [DecidableEq I] [DecidableEq G] in
theorem hasDerivAt_quadraticObjective (rate : ℝ) (p d : Params I G) :
    HasDerivAt (fun s : ℝ => quadraticObjective rate (p+s • d))
      (quadraticDataPartial p d + 2*rate*euclideanCovector p d) 0 := by
  have hs (a : G) := HasDerivAt.fun_sum (u := (univ : Finset G)) (fun b _ => hasDerivAt_qCE p d a b)
  have ht := HasDerivAt.fun_sum (u := (univ : Finset G)) (fun a _ => hs a)
  have h := (ht.div_const ((Fintype.card G:ℝ)^2)).fun_add ((hasDerivAt_qPenalty p d).const_mul rate)
  simpa [Pi.add_apply, quadraticObjective,quadraticDataPartial,tableMean, mul_left_comm, mul_assoc, mul_comm] using h

omit [DecidableEq I] [DecidableEq G] in
theorem continuous_quadraticDataPartial (d : Params I G) :
    Continuous (fun p : Params I G => quadraticDataPartial p d) := by
  have h (a b c : G) : Continuous (fun p : Params I G => quadraticLogits p a b c) := by
    unfold quadraticLogits
    fun_prop
  have hh (a b c : G) : Continuous (fun p : Params I G => softmaxQ (quadraticLogits p a b) c) := by
    unfold softmaxQ
    refine (Real.continuous_exp.comp (h a b c)).div
      (continuous_finsetSum _ (fun j _ => Real.continuous_exp.comp (h a b j))) ?_
    intro p
    exact (sum_pos (fun c _ => Real.exp_pos _) univ_nonempty).ne'
  unfold quadraticDataPartial tableMean quadraticDLogits
  fun_prop

theorem continuous_quadraticR : Continuous (quadraticR (I:=I) (G:=G)) := by
  unfold quadraticR
  exact (continuous_pi fun i => continuous_pi fun a => continuous_quadraticDataPartial _).prodMk
    ((continuous_pi fun i => continuous_pi fun a => continuous_quadraticDataPartial _).prodMk
      (continuous_pi fun i => continuous_pi fun a => continuous_quadraticDataPartial _))

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.hasDerivAt_quadraticObjective
#print axioms MAIS.O5Regular.continuous_quadraticR
