import SignedTailRounded
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def TaylorModel.mulAt (x y : TaylorModel ι κ) (B:ℝ) (fresh:κ) : TaylorModel ι κ :=
  ⟨x.c*y.c,fun i=>x.c*y.a i+y.c*x.a i,
    fun i j=>x.c*y.H i j+y.c*x.H i j+(x.a i*y.a j+x.a j*y.a i)/2,
    fun j=>x.c*y.k j+y.c*x.k j+(if j=fresh then B else 0)⟩

theorem TaylorModel.update_eval_same (x:TaylorModel ι κ) (f:κ) (h:x.k f=0) (v:ι→ℝ) (u:κ→ℝ) (e:ℝ) :
    x.eval v (Function.update u f e)=x.eval v u := by
  unfold TaylorModel.eval TaylorModel.tails
  congr 3
  funext j
  by_cases hj:j=f
  · subst j; simp [h]
  · simp [Function.update_of_ne hj]

theorem signedGraph_mulAt_step (nodes:ν→TaylorModel ι κ) (i j:ν) (B:ℝ) (fresh:κ)
    (hfresh:∀ k, (nodes k).k fresh=0)
    (hB:(nodes i).linearNorm*(nodes j).otherNorm+(nodes j).linearNorm*(nodes i).otherNorm+(nodes i).otherNorm*(nodes j).otherNorm ≤ B)
    (v:ι→ℝ) (u:κ→ℝ) (hv:∀ i, |v i| ≤ 1) (hu:∀ j, |u j| ≤ 1) :
    ∃ u':κ→ℝ, (∀ j, |u' j| ≤ 1) ∧ (∀ k, (nodes k).eval v u'=(nodes k).eval v u) ∧
      ((nodes i).mulAt (nodes j) B fresh).eval v u'=(nodes i).eval v u*(nodes j).eval v u := by
  let x:=nodes i; let y:=nodes j
  obtain ⟨r,hr,hpres,he⟩:=x.mulWithBound_eval y B hB v u hv hu
  let u' := Function.update u fresh (r none)
  refine ⟨u',?_,fun k=>(nodes k).update_eval_same fresh (hfresh k) v u (r none),?_⟩
  · intro k; by_cases hk:k=fresh
    · subst k; simpa [u'] using hr none
    · simpa [u',Function.update_of_ne hk] using hu k
  change (x.mulAt y B fresh).eval v u'=x.eval v u*y.eval v u
  rw [←he]
  have hq : (x.mulAt y B fresh).quadratic v=(x.mulWithBound y B).quadratic v := by
    unfold TaylorModel.quadratic TaylorModel.mulAt TaylorModel.mulWithBound TaylorModel.mul
    simp only [add_mul,Finset.sum_add_distrib]
    rw [quadratic_sym (fun i j=>x.a i*y.a j) v]
  have htold : (∑ k, (x.c*y.k k+y.c*x.k k)*u' k) = ∑ k, (x.c*y.k k+y.c*x.k k)*r (some k) := by
    apply Finset.sum_congr rfl
    intro k _; by_cases hk:k=fresh
    · subst k; simp [x,y,hfresh]
    · simp [u',Function.update_of_ne hk,hpres]
  have htnew : (∑ k:κ, (if k=fresh then B else 0)*u' k)=B*r none := by
    rw [Finset.sum_eq_single fresh]
    · simp [u']
    · intro k _ hk; simp [hk]
    · simp
  have ht : (x.mulAt y B fresh).tails u'=(x.mulWithBound y B).tails r := by
    unfold TaylorModel.tails TaylorModel.mulAt TaylorModel.mulWithBound TaylorModel.mul
    simp only [add_mul,Finset.sum_add_distrib,Fintype.sum_option]
    simp only [add_mul,Finset.sum_add_distrib] at htold
    rw [htold,htnew]
    ac_rfl
  unfold TaylorModel.eval
  rw [hq,ht]
  rfl

#print axioms signedGraph_mulAt_step
end
end ChapterSixVolume
