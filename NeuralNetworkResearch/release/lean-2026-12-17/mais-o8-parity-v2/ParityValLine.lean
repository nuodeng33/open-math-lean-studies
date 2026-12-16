import ParityValRoots
/-! In the finite residue, preserving the line on the two test vectors
would fix the second coordinate of the β-eigenvector as well. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra F K]
  {z t G E α β d : K} {n : ℕ}


def ua (K : Type) [Field K] : Vec K := (1,0,0)
def ub (d : K) : Vec K := (0,d,1)

theorem test_vector (h : Spec F z t G α β) (d : K) (n : ℕ) :
    let u := turns z t G (ua K) n
    let v := turns z t G (ub d) n
    (d*(β-1)*u.1+G*v.1 = β^n*(d*(β-1))) ∧
    (d*(β-1)*u.2.1+G*v.2.1 = β^n*(d*G)) := by
  induction n with
  | zero => simp [turns,ua,ub,mul_comm]
  | succ n ih =>
    simp only [turns,rot,pow_succ]
    obtain ⟨hu,hv⟩ := ih
    constructor
    · linear_combination z*hu + t*hv + (β^n*d)*h.beta_root
    · linear_combination G*hu + hv

theorem finite_no_line (h : Spec F z t G α β) (hd : d≠0) (hn : 0<n)
    (hu : OnCut d (turns z t G (ua K) n))
    (hv : OnCut d (turns z t G (ub d) n)) : False := by
  have hh := (test_vector h d n).2
  unfold OnCut at hu hv
  rw [turns_third] at hu hv
  change (turns z t G (ua K) n).2.1 = d*0 at hu
  change (turns z t G (ub d) n).2.1 = d*1 at hv
  rw [mul_zero] at hu
  rw [mul_one] at hv
  rw [hu,hv,mul_zero,zero_add,mul_comm G d] at hh
  exact h.beta_pow hn (mul_right_cancel₀ (mul_ne_zero hd h.gn)
    (hh.symm.trans (one_mul _).symm))

theorem cov_scalar {x : Vec K} {c : K} (h : (β-1)*z+t*G=β*(β-1))
    (he : turns z t G x n=c • x) : β^n=c ∨ cov β t x=0 := by
  have h₀ := cov_turns h x n
  rw [he] at h₀
  by_cases hn : cov β t x=0
  · exact .inr hn
  · left
    apply mul_right_cancel₀ hn
    rw [←h₀]
    change (β-1)*(c*x.1)+t*(c*x.2.1) = c*((β-1)*x.1+t*x.2.1)
    ring

theorem cut_vertical (h : Spec F z t G α β) (hn : 0<n) {x : Vec K}
    (hx : x≠0) (hc : OnCut d x) (hv : x.2.2=0) {c : K}
    (he : turns z t G x n=c • x) :
    x.1 ≠ 0 ∧ x.2.1=0 ∧ (α/β)^n=1 := by
  have hb : x.2.1=0 := (show x.2.1=d*x.2.2 from hc).trans (by rw [hv,mul_zero])
  have ha : x.1≠0 := by
    intro hu
    apply hx
    exact Prod.ext hu (Prod.ext hb hv)
  have hα := (cov_scalar h.alpha_root he).resolve_right (by
    rw [cov,hb,mul_zero,add_zero]
    exact mul_ne_zero (sub_ne_zero.mpr h.alpha_ne_one) ha)
  have hβ := (cov_scalar h.beta_root he).resolve_right (by
    rw [cov,hb,mul_zero,add_zero]
    exact mul_ne_zero (sub_ne_zero.mpr h.beta_ne_one) ha)
  refine ⟨ha,hb,?_⟩
  rw [div_pow,hα.trans hβ.symm,div_self (pow_ne_zero _ h.beta_ne)]

theorem oblique_formula (h : Spec F z t G α β) {x : Vec K}
    (hc : cov β t x=0) (ha : x.1*G=(α-1)*x.2.1) (n : ℕ) :
    (turns z t G x n).1 = α^n*x.1 ∧ (turns z t G x n).2.1 = α^n*x.2.1 := by
  induction n with
  | zero => simp [turns]
  | succ n ih =>
    simp only [turns,rot,ih.1,ih.2,pow_succ]
    unfold cov at hc
    rw [h.sum]
    constructor
    · linear_combination (α^n)*hc
    · linear_combination (α^n)*ha

theorem cut_oblique (h : Spec F z t G α β) (hn : 0<n) {x : Vec K}
    (hc : OnCut d x) (hd : d≠0) (hv : x.2.2≠0) {c : K}
    (he : turns z t G x n=c • x) :
    c=1 ∧ cov β t x=0 ∧ x.1*G=(α-1)*x.2.1 ∧ x.1≠0 ∧ α^n=1 := by
  have hc' : c=1 := by
    have ht := turns_third z t G x n
    rw [he] at ht
    exact mul_right_cancel₀ hv (ht.trans (one_mul _).symm)
  have he' := (cov_scalar h.beta_root he).resolve_left
    (fun h₁ => h.beta_pow hn (h₁.trans hc'))
  have ha : x.1*G=(α-1)*x.2.1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.beta_ne_one)
    unfold cov at he'
    linear_combination G*he' - x.2.1*h.prod
  have hnz : x.1≠0 := by
    intro hu
    rw [hu,zero_mul] at ha
    exact mul_ne_zero (sub_ne_zero.mpr h.alpha_ne_one)
      ((show x.2.1=d*x.2.2 from hc).symm ▸ mul_ne_zero hd hv) ha.symm
  refine ⟨hc',he',ha,hnz,?_⟩
  have hf := (oblique_formula h he' ha n).1
  rw [he,hc',one_smul] at hf
  exact mul_right_cancel₀ hnz (hf.symm.trans (one_mul _).symm)

#print axioms finite_no_line
#print axioms cut_vertical
#print axioms cut_oblique

end MAIS.CoinLine.Parity.Val
