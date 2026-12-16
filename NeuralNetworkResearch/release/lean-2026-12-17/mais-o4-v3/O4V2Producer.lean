import MAISParametricSignature
import Mathlib.Algebra.MvPolynomial.PDeriv
import O4V2Power
import O4V2Sublevel
import O4V2TraceAndCount
/-! §5.2: analytic partial derivatives as polynomial evaluations; stationarity
is a pure-power system whose strict degree drop is independent of input. -/
open MvPolynomial
open scoped BigOperators Classical Topology
namespace MAIS.O4.V2.Patch
noncomputable section
open Diamond
variable {ι : Type}

def visit (x : ι → ℝ) (i : ι) (t : ℝ) := fun j => x j + if j=i then t else 0

@[simp] theorem visit_zero (x : ι → ℝ) (i : ι) : visit x i 0 = x := by funext; simp [visit]

theorem vis_cont (x : ι → ℝ) (i : ι) : Continuous (visit x i) := by
  apply continuous_pi; intro j; unfold visit; by_cases h : j=i <;> simp [h] <;> fun_prop

theorem variable_derivative (x : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ => visit x i t j) (if j = i then 1 else 0) 0 := by
  by_cases h : j = i
  · simpa [visit,h] using (hasDerivAt_id' (0:ℝ)).const_add (x i)
  · simpa [visit,h] using hasDerivAt_const (0:ℝ) (x j)

theorem partial_eval (x : ι → ℝ) (i : ι) (p : Poly ι) :
    HasDerivAt (fun t : ℝ => aeval (visit x i t) p) (aeval x (pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const (0:ℝ) a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    simpa only [pderiv_mul,map_mul,map_add,pderiv_X,Pi.single_apply,apply_ite (aeval x),map_one,map_zero,aeval_X,visit_zero] using hp.mul (variable_derivative x i j)

theorem diff_small (p : Poly ι) (i : ι) {a : ℕ} (hd : p.totalDegree ≤ a) :
    (pderiv i p).totalDegree ≤ a-1 := by
  rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  rw [pderiv_monomial]
  by_cases hz : v i = 0
  · simp [hz]
  have hh : head 1 i ≤ v := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
  have he : wt (v - head 1 i) + 1 = wt v := by
    exact (congrArg (fun z => wt (v - head 1 i) + z) (wt_head 1 i).symm).trans ((wt_add _ _).symm.trans (congrArg wt (tsub_add_cancel_of_le hh)))
  have ha : wt v ≤ a := (le_totalDegree hv).trans hd
  exact (totalDegree_monomial_le _ _).trans (show wt (v-head 1 i) ≤ a-1 by omega)

def rhs (A : Poly ι) (a : ℕ) (w : ℝ) (i : ι) : Poly ι :=
  C (((a:ℝ)+1)*w)⁻¹ * pderiv i A

theorem degree (A : Poly ι) (a : ℕ) (w : ℝ) (h : A.totalDegree < a) (i : ι) :
    (rhs A a w i).totalDegree < a := by
  refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
  rw [totalDegree_C,zero_add]
  exact (diff_small A i le_rfl).trans_lt (lt_of_le_of_lt (Nat.sub_le _ _) h)

variable [Fintype ι]
theorem top_diff (x : ι → ℝ) (i : ι) (a : ℕ) :
    HasDerivAt (fun t => ∑ j, (visit x i t j)^(a+1)) (((a:ℝ)+1)*(x i)^a) 0 := by
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
    (variable_derivative x i j).pow (a+1)
  simpa [mul_ite] using hh

theorem stationary (U : (ι → ℝ) → ℝ) (x : ι → ℝ) (A : Poly ι) (a : ℕ) {w : ℝ}
    (hw : 0 < w) (h : ∀ i, HasDerivAt (fun t => U (visit x i t)) (aeval x (pderiv i A)) 0)
    (hm : IsLocalMax (fun z => U z - w * ∑ j, (z j)^(a+1)) x) :
    ∀ i, x i ^ a = aeval x (rhs A a w i) := by
  intro i
  have hx : IsLocalMax (fun t => U (visit x i t) - w * ∑ j, (visit x i t j)^(a+1)) 0 := by
    apply IsLocalMax.comp_continuous (g:=visit x i) (b:=0) (f:=fun z => U z - w * ∑ j, (z j)^(a+1)) _ (vis_cont x i).continuousAt
    simpa using hm
  have hz := hx.hasDerivAt_eq_zero ((h i).sub ((top_diff x i a).const_mul w))
  simp only [rhs,map_mul,aeval_C,Algebra.algebraMap_self_apply,inv_mul_eq_div]
  field_simp
  linarith
#print axioms partial_eval
#print axioms diff_small
#print axioms degree
#print axioms stationary
end
end MAIS.O4.V2.Patch
/-! §5.2–3. Construct every Hermite matrix entry over the parameter ring
*before* specialization. Even if support drops, reducing at a specialized
point commutes with evaluating the symbolic normal form. -/
open scoped BigOperators Classical
open MvPolynomial SignType
namespace MAIS.O4.V2.Symbolic
noncomputable section
open Diamond
variable {ι S : Type} [CommRing S] {a : ℕ}
variable (p : ι → MvPolynomial ι S) (hd : ∀ i, (p i).totalDegree < a)

include hd in
theorem smallerR (i : ι) (u : Exps ι) (v : Exps ι) (hv : v ∈ (p i).support) :
    wt (u+v) < wt (u+head a i) := by
  rw [wt_add,wt_add,wt_head]
  exact Nat.add_lt_add_left (lt_of_le_of_lt (le_totalDegree hv) (hd i)) _

def nfR (p : ι → MvPolynomial ι S) (hd : ∀ i, (p i).totalDegree < a)
    (v : Exps ι) : MvPolynomial ι S :=
  if h : Small a v then monomial v 1 else
    let i := (Diamond.split h).choose
    let u := v - head a i
    ∑ w ∈ (p i).support.attach, C (coeff w.val (p i)) * nfR p hd (u + w.val)
termination_by wt v
decreasing_by
  have he : u + head a i = v := tsub_add_cancel_of_le (Diamond.split h).choose_spec
  exact (smallerR p hd i u w.val w.prop).trans_eq (congrArg wt he)

def reduce (r : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ u ∈ r.support, C (coeff u r) * nfR p hd u

variable (v : S →+* ℝ)

def specialized : ι → Poly ι := fun i => MvPolynomial.map v (p i)

include hd in
theorem deg (i : ι) : (specialized p v i).totalDegree < a :=
  lt_of_le_of_lt (Finset.sup_le fun _ hw => le_totalDegree ((support_map_subset v (p i)) hw)) (hd i)

theorem nfR_correct (x : Exps ι) :
    MvPolynomial.map v (nfR p hd x) = nf (specialized p v) (deg p hd v) x := by
  induction x using (measure (fun u : Exps ι => wt u)).wf.induction with
  | h x ih =>
    rw [nfR]
    by_cases h : Small a x
    · rw [dif_pos h,nf,dif_pos h,map_monomial,map_one]
    rw [dif_neg h,chosen _ _ x h]
    let i := (Diamond.split h).choose
    let u := x - head a i
    have he : u + head a i = x := tsub_add_cancel_of_le (Diamond.split h).choose_spec
    have ht := Finset.sum_attach (p i).support (fun w => C (coeff w (p i)) * nfR p hd (u+w))
    rw [ht,map_sum,step]
    change _ = ∑ w ∈ (specialized p v i).support, coeff w (specialized p v i) •
      nf (specialized p v) (deg p hd v) (u+w)
    have hs : (specialized p v i).support ⊆ (p i).support := support_map_subset v (p i)
    rw [Finset.sum_subset hs (f:=fun w =>
      coeff w (specialized p v i) • nf (specialized p v) (deg p hd v) (u+w))] 
    · apply Finset.sum_congr rfl
      intro w hw
      rw [map_mul,map_C,ih _ ((smallerR p hd i u w hw).trans_eq (congrArg wt he)),C_mul']
      simp only [specialized,coeff_map]
    · intro w _ hw
      rw [notMem_support_iff.mp hw,zero_smul]

theorem reduce_correct (r : MvPolynomial ι S) :
    MvPolynomial.map v (reduce p hd r) =
      reduction (specialized p v) (deg p hd v) (MvPolynomial.map v r) := by
  rw [reduce,map_sum]
  conv_rhs => rw [r.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_monomial,red_mon,map_mul,map_C,nfR_correct,C_mul']

variable [Fintype ι]
def matrix (g : MvPolynomial ι S) : Matrix (Index ι a) (Index ι a) S :=
  fun i j => ∑ k : Index ι a, coeff (exponent k) (reduce p hd (g *
    monomial (exponent i + exponent j + exponent k) 1))

theorem matrix_correct (g : MvPolynomial ι S) :
    (matrix p hd g).map v =
      Trace.hermite (powerBasis (specialized p v) (deg p hd v))
        (Ideal.Quotient.mk (relations a (specialized p v)) (MvPolynomial.map v g)) := by
  ext i j
  rw [hermite_entry,Matrix.map_apply,matrix]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← coeff_map,reduce_correct,map_mul,map_monomial,map_one]

#print axioms nfR_correct
#print axioms reduce_correct
#print axioms matrix_correct
end
end MAIS.O4.V2.Symbolic
/-! Remove the positive infinitesimal by branching on the first
nonzero specialized coefficient. Both zero tests and arbitrary
parameter values are included; no exchange of limits. -/
open scoped BigOperators Classical Topology Polynomial
open SignType Set Filter
open MAIS.PolynomialBranches MAIS.ParametricPolynomials MAIS.RealQuantifierElimination
namespace MAIS.O4.V2.Germ
noncomputable section
open private MAIS.RealQuantifierElimination.splitPolynomial
  MAIS.RealQuantifierElimination.eval_splitPolynomial from MAISRealQuantifierElimination

variable {ι α : Type}
def scan : Coefficients ι → SignTree ι SignType
  | [] => .leaf 0
  | a :: l => a.signTree.bind fun s => if s = 0 then scan l else .leaf s

theorem scan_correct (x : ι → ℝ) (l : Coefficients ι) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), sign ((specialize x l).eval δ) = (scan l).run x := by
  induction l with
  | nil => simp [scan]
  | cons a l ih =>
    rw [scan,SignTree.run_bind,Expr.run_signTree]
    by_cases ha : a.eval x = 0
    · filter_upwards [eventually_mem_nhdsWithin,ih] with δ hd he
      simp [ha,sign_mul,sign_pos (show 0 < δ from hd),he]
    · let p := specialize x (a::l)
      have hp : p.eval 0 = a.eval x := by simp [p]
      rw [if_neg (sign_ne_zero.mpr ha),SignTree.run_leaf]
      rcases lt_or_gt_of_ne ha with h|h
      · have ht : ∀ᶠ δ in 𝓝 (0:ℝ), p.eval δ < 0 :=
          p.continuous.continuousAt.eventually (gt_mem_nhds (hp.trans_lt h))
        filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with δ hδ
        exact (sign_neg hδ).trans (sign_neg h).symm
      · have ht : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < p.eval δ :=
          p.continuous.continuousAt.eventually (lt_mem_nhds (h.trans_eq hp.symm))
        filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with δ hδ
        exact (sign_pos hδ).trans (sign_pos h).symm

def remove : SignTree (Option ι) α → SignTree ι α
  | .leaf a => .leaf a
  | .test p k => (scan (MAIS.RealQuantifierElimination.splitPolynomial p)).bind fun s => remove (k s)

theorem remove_correct (x : ι → ℝ) (t : SignTree (Option ι) α) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), t.run (fun i => Option.elim i δ x) = (remove t).run x := by
  induction t with
  | leaf => simp [remove]
  | test p k ih =>
    filter_upwards [scan_correct x (MAIS.RealQuantifierElimination.splitPolynomial p),eventually_all.mpr ih] with δ h hh
    rw [MAIS.RealQuantifierElimination.eval_splitPolynomial] at h
    rw [remove,SignTree.run_test,SignTree.run_bind,h,hh]

theorem accept (x : ι → ℝ) (t : SignTree (Option ι) Bool) :
    (remove t).run x = true ↔
    ∀ᶠ δ in 𝓝[>] (0:ℝ), t.run (fun i => Option.elim i δ x) = true := by
  constructor
  · exact fun h => (remove_correct x t).mono fun _ he => he.trans h
  · intro h
    obtain ⟨_,he,hg⟩ := ((remove_correct x t).and h).exists
    exact he.symm.trans hg
#print axioms scan_correct
#print axioms remove_correct
#print axioms accept
end
end MAIS.O4.V2.Germ
/-! From the same symbolic quotient to a finite sign tree for all the
parameters. Applies to zero specializations and nonradical ideals.
We compute signatures by symmetric elimination, equivalent to their
definition as positive inertia minus negative inertia. -/
open scoped BigOperators Classical Topology
open MvPolynomial SignType Set Filter
open MAIS.PolynomialBranches MAIS.PolynomialSigns MAIS.ParametricSignature
namespace MAIS.O4.V2.Decision
noncomputable section
open Diamond
variable {ι J κ β : Type} {a : ℕ}

abbrev K (κ : Type) := MvPolynomial κ ℚ
abbrev P (κ ι : Type) := MvPolynomial ι (K κ)

variable (w : κ → Expr β)

def setting (x : β → ℝ) : K κ →+* ℝ := (aeval (fun i => Expr.eval x (w i))).toRingHom

theorem represent (u : K κ) : ∃ e : Expr β, ∀ x, Expr.eval x e = setting w x u := by
  induction u using MvPolynomial.induction_on with
  | C r => exact ⟨.polynomial (C r), by intro x; simp [setting,Expr.eval]⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g, by intro x; simp only [Expr.eval_add,hf,hg,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨f,hf⟩ := hp
    exact ⟨f*w i, by intro x; rw [Expr.eval_mul,hf,map_mul]; simp [setting]⟩

def repr (u : K κ) : Expr β := (represent w u).choose

variable [Fintype ι] (p : ι → P κ ι) (hd : ∀ i, (p i).totalDegree < a)
def query (g : P κ ι) : SignTree β ℤ :=
  compileSignature ((Symbolic.matrix p hd g).map (repr w))

theorem query_correct (g : P κ ι) (x : β → ℝ) :
    (((query w p hd g).run x : ℤ) : ℚ) =
      Trace.query (powerBasis (Symbolic.specialized p (setting w x)) (Symbolic.deg p hd (setting w x)))
        (MvPolynomial.map (setting w x) g) := by
  rw [query,run_compileSignature,Trace.query,← Symbolic.matrix_correct]
  have he : ((Symbolic.matrix p hd g).map (repr w)).map (Expr.eval x) =
      (Symbolic.matrix p hd g).map (setting w x) := by
    ext i j
    exact (represent w _).choose_spec x
  rw [he]

variable [Fintype J] [DecidableEq J] (g : J → P κ ι) (ok : (J → SignType) → Bool)

def accepts (counts : (J → Fin 3) → ℤ) : Bool :=
  decide (∃ s : J → SignType, ok s = true ∧
    0 < ∑ e : J → Fin 3, (∏ i, indicatorCoeff (s i) (e i)) * (counts e : ℚ))

def compile : SignTree β Bool :=
  (SignTree.sequenceFinite fun e : J → Fin 3 =>
    query w p hd (∏ i, g i ^ (e i).val)).bind fun v => .leaf (accepts ok v)

def valid (a : ℕ) (x : β → ℝ) : Prop :=
  ∃ z : ι → ℝ, (∀ i, z i ^ a = aeval z (MvPolynomial.map (setting w x) (p i))) ∧
      ok (Trace.pattern (fun j => MvPolynomial.map (setting w x) (g j)) z) = true

theorem compile_correct (x : β → ℝ) :
    (compile w p hd g ok).run x = true ↔ valid w p g ok a x := by
  rw [compile,SignTree.run_bind,SignTree.run_sequenceFinite,SignTree.run_leaf,accepts,decide_eq_true_eq]
  have he := Diamond.joint (Symbolic.specialized p (setting w x)) (Symbolic.deg p hd (setting w x))
    (fun j => MvPolynomial.map (setting w x) (g j)) (fun s => ok s = true)
  exact Iff.trans (by simp only [Trace.count,query_correct,map_prod,map_pow]) he.symm

variable (v : κ → Expr (Option β))
theorem decide_inf (x : β → ℝ) :
    (Germ.remove (compile v p hd g ok)).run x = true ↔
      ∀ᶠ δ in 𝓝[>] (0:ℝ), valid v p g ok a (fun i => Option.elim i δ x) := by
  rw [Germ.accept]
  simp only [compile_correct]

#print axioms query_correct
#print axioms compile_correct
#print axioms decide_inf
end
end MAIS.O4.V2.Decision
