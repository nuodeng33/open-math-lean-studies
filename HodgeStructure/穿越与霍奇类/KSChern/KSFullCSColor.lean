import KSFullCSIntegrate

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def adjointMap (N : Type*) [Fintype N] : End N →L[ℝ] End N :=
  LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=End N) (F':=End N)
    { toFun := Matrix.conjTranspose
      map_add' := fun _ _ => Matrix.conjTranspose_add _ _
      map_smul' := by
        intro r A
        rw [Matrix.conjTranspose_smul,star_trivial,RingHom.id_apply] }

def skew (A : Forms N) := ∀ u x, (A u x)ᴴ = - A u x

variable {A : Forms N}

omit [DecidableEq N] in
theorem ddSkew {f : Values N} (h : ContDiff ℝ ∞ f) (p : ∀ x, (f x)ᴴ = -f x)
    (u x : V) : (dd u f x)ᴴ = -dd u f x := by
  have k : (fun y => adjointMap N (f y)) = -f := funext p
  have v := ddLinear (adjointMap N) h u
  have z := congrFun v.symm x
  have y : dd u (fun t => adjointMap N (f t)) x = dd u (-f) x := congrArg (fun w : Values N => dd u w x) k
  refine z.trans (y.trans ?_)
  rw [dd,fderiv_neg]
  rfl

theorem fieldSkew (a : smooth A) (h : skew A) (u v x : V) :
    (field A u v x)ᴴ = -field A u v x := by
  simp only [field,bracket,exterior,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
    Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    ddSkew (a u) (h u),ddSkew (a v) (h v),h u,h v,neg_mul_neg]
  abel

abbrev Colour (N : Type*) := N × N × Bool

def component (i : Colour N) : End N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=End N) (F':=ℝ)
    { toFun M := if i.2.2 then (M i.1 i.2.1).im else (M i.1 i.2.1).re
      map_add' := by intro X Y; cases e : i.2.2 <;> simp
      map_smul' := by
        intro t X
        cases e : i.2.2 <;> simp [Complex.real_smul] }

omit [DecidableEq N] in
theorem pairComponents (X Y : End N) (h : Xᴴ = -X) :
    ∑ i : Colour N, component i X * component i Y = pair X Y := by
  have p : pair X Y = (Xᴴ*Y).trace.re := by rw [h,neg_mul,Matrix.trace_neg,Complex.neg_re]; rfl
  rw [p,Matrix.trace]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Matrix.diag_apply,Matrix.mul_apply,
     Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,Complex.star_def,Complex.conj_re,
     Complex.conj_im,neg_mul,sub_neg_eq_add]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (X j i).im * (Y j i).im + (X j i).re * (Y j i).re = _
  exact add_comm _ _

end
end KSChern
