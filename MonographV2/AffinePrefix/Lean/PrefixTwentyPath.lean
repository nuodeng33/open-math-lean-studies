import PrefixTwentyRows
import StructureCompetition.PrefixFamilies.PlanePath
noncomputable section
open Polynomial StructureCompetition.PrefixFamilies
namespace MF25.PrefixTwenty.Data
variable (s : Data)
def move (t : ℝ) : Data :=
  ⟨s.θ,s.W+C t*X^9,s.R+C (t^4)*X^9⟩
def out := s.W^2-s.R
def ga : P := X+C (s.h-5*s.θ.u/2)
def gb : P := X^2+C (2*s.h+4*s.θ.u)*X+C (-8*s.delta)
def gc : P := X^4+C (s.θ.u^2-2*s.θ.v)*X+C (2*s.pole)
def guard := s.ga*s.gb*s.gc
theorem guard_ne : s.guard≠0 := by
  apply mul_ne_zero
  · apply mul_ne_zero
    · intro h; have v := congrArg (fun q : P => q.coeff 1) h
      norm_num [ga,coeff_C,coeff_X] at v
    · intro h; have v := congrArg (fun q : P => q.coeff 2) h
      norm_num [gb,coeff_C,coeff_X,coeff_X_pow] at v
  · intro h; have v := congrArg (fun q : P => q.coeff 4) h
    change s.gc.coeff 4=(0:P).coeff 4 at v
    simp only [gc,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at v
    norm_num at v
theorem ga_eval (t : ℝ) : s.ga.eval t = 2*((s.move t).h/2-5*(s.move t).θ.u/4) := by
  norm_num [ga,h,move,coeff_X_pow];ring
theorem gb_eval (t : ℝ) : s.gb.eval t = -8*(s.move t).delta := by
  norm_num [gb,delta,h,move,coeff_X_pow];ring
theorem gc_eval (t : ℝ) : s.gc.eval t = 2*(s.move t).pole := by
  simp only [gc,pole,z₀,h,move,coeff_add,coeff_C_mul,coeff_X_pow,eval_pow,eval_add,eval_mul,eval_X,eval_C]
  norm_num;ring
theorem guards (t : ℝ) (ht : s.guard.eval t ≠ 0) : (s.move t).delta≠0 ∧
    (s.move t).h/2-5*(s.move t).θ.u/4 ≠ 0 ∧ (s.move t).pole≠0 := by
  rw [guard,eval_mul,eval_mul,ga_eval,gb_eval,gc_eval] at ht
  obtain ⟨⟨a,b⟩,c⟩ := (mul_ne_zero_iff.mp ht).imp_left mul_ne_zero_iff.mp
  exact ⟨(mul_ne_zero_iff.mp b).2,(mul_ne_zero_iff.mp a).2,(mul_ne_zero_iff.mp c).2⟩
theorem closure_path {n : ℕ} {S : Set (VectorAt n)} (f : ℝ → VectorAt n)
    (cont : Continuous f) (mem : ∀ t, s.guard.eval t ≠ 0 → f t ∈ S) : f 0 ∈ closure S := by
  obtain ⟨b,hb⟩ : ∃ b : ℝ, s.guard.eval b ≠ 0 := by
    by_contra! h; exact s.guard_ne (Polynomial.funext h)
  have hh := path_closure (fun t => f (b*t)) (cont.comp (continuous_const.mul continuous_id))
    (s.guard.comp (C b*X)) (by simpa [eval_comp] using hb) (S:=S)
    (fun t ht => mem _ (by simpa [eval_comp] using ht))
  simpa using hh

theorem move_caps (m : s.W.Monic) (d : s.W.natDegree=10) (r : s.R.natDegree<10) (t : ℝ) :
    (s.move t).W.Monic ∧ (s.move t).W.natDegree=10 ∧ (s.move t).R.natDegree<10 := by
  have h (a : ℝ) : (C a*X^9).natDegree ≤9 := (natDegree_C_mul_le ..).trans (natDegree_X_pow 9).le
  have hs : (C t*X^9).natDegree<s.W.natDegree := by linarith [h t]
  exact ⟨m.add_of_left (degree_lt_degree hs),(natDegree_add_eq_left_of_natDegree_lt hs).trans d,
    (natDegree_add_le ..).trans_lt (max_lt r ((h _).trans_lt (by decide)))⟩
theorem out_degree (m : s.W.Monic) (d : s.W.natDegree=10) (r : s.R.natDegree<10) :
    s.out.Monic ∧ s.out.natDegree=20 := by
  have high : (s.W^2).natDegree=20 := by rw [natDegree_pow,d]
  have lo : s.R.natDegree < (s.W^2).natDegree := by omega
  exact ⟨(m.pow 2).sub_of_left (degree_lt_degree lo),(natDegree_sub_eq_left_of_natDegree_lt lo).trans high⟩
theorem continuous_out (a : ℝ) : Continuous (fun t : ℝ => vector 20 (C a*(s.move t).out)) := by
  apply continuous_pi; intro i
  simp only [vector,coeff_C_mul,out,coeff_sub,pow_two]
  simp only [coeff_mul]
  simp only [move,coeff_add,coeff_C_mul]
  fun_prop
#print axioms closure_path
end MF25.PrefixTwenty.Data
