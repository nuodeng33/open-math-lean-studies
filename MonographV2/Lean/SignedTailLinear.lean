import SignedTail
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def TaylorModel.add (x y : TaylorModel ι κ) : TaylorModel ι κ :=
  ⟨x.c+y.c, fun i => x.a i+y.a i, fun i j => x.H i j+y.H i j, fun k => x.k k+y.k k⟩

def TaylorModel.smul (s : ℝ) (x : TaylorModel ι κ) : TaylorModel ι κ :=
  ⟨s*x.c, fun i => s*x.a i, fun i j => s*x.H i j, fun k => s*x.k k⟩

theorem TaylorModel.add_eval (x y : TaylorModel ι κ) (v : ι → ℝ) (u : κ → ℝ) :
    (x.add y).eval v u = x.eval v u + y.eval v u := by
  unfold TaylorModel.eval TaylorModel.linear TaylorModel.quadratic TaylorModel.tails TaylorModel.add
  simp only [add_mul,Finset.sum_add_distrib]
  ring

theorem TaylorModel.smul_eval (s : ℝ) (x : TaylorModel ι κ) (v : ι → ℝ) (u : κ → ℝ) :
    (x.smul s).eval v u = s*x.eval v u := by
  unfold TaylorModel.eval TaylorModel.linear TaylorModel.quadratic TaylorModel.tails TaylorModel.smul
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- Fresh multiplication tail: lift all old models with a zero coefficient for the new symbol;
thus no re-selection of old remainder values is made. -/
def TaylorModel.extend (x : TaylorModel ι κ) : TaylorModel ι (Option κ) :=
  ⟨x.c,x.a,x.H,fun o => match o with | none => 0 | some j => x.k j⟩

theorem TaylorModel.extend_eval (x : TaylorModel ι κ) (v : ι → ℝ) (u : Option κ → ℝ) :
    x.extend.eval v u = x.eval v (fun j => u (some j)) := by
  unfold TaylorModel.eval TaylorModel.linear TaylorModel.quadratic TaylorModel.tails TaylorModel.extend
  simp only [Fintype.sum_option,zero_mul,zero_add]

/-- The exact coefficient cancellation for two signed output combinations is preserved
all the way to the common remainder assignment. -/
theorem TaylorModel.signedOutput_bound (x y : TaylorModel ι κ) (v : ι → ℝ) (u : κ → ℝ)
    (a b : ℝ) (hv : ∀ i, |v i| ≤ 1) (hu : ∀ j, |u j| ≤ 1) :
    |a*x.eval v u+b*y.eval v u| ≤
      |((x.smul a).add (y.smul b)).c| +
        ((x.smul a).add (y.smul b)).linearNorm +
        ((x.smul a).add (y.smul b)).otherNorm := by
  have h := ((x.smul a).add (y.smul b)).abs_eval _ _ hv hu
  rw [TaylorModel.add_eval, TaylorModel.smul_eval,TaylorModel.smul_eval] at h
  exact h

#print axioms TaylorModel.signedOutput_bound
#print axioms TaylorModel.extend_eval
end
end ChapterSixVolume
