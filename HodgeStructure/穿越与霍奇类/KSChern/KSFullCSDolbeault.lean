import KSFullCSContra

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def sections (N : Type*) [Fintype N] [DecidableEq N] : Subring (Values N) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by change ContDiff ℝ ∞ (fun _ : V => (0:End N)); exact contDiff_const
  one_mem' := by change ContDiff ℝ ∞ (fun _ : V => (1:End N)); exact contDiff_const
  add_mem' := by
    intro f g a b
    change ContDiff ℝ ∞ f at a
    change ContDiff ℝ ∞ g at b
    exact a.add b
  neg_mem' := by
    intro f a
    change ContDiff ℝ ∞ f at a
    exact a.neg
  mul_mem' := by
    intro f g a b
    change ContDiff ℝ ∞ f at a
    change ContDiff ℝ ∞ g at b
    exact a.mul b

abbrev Sec (N : Type*) [Fintype N] [DecidableEq N] := ↥(sections N)

theorem reg (f : Sec N) : ContDiff ℝ ∞ f.val := f.property

def weight (c : ℂ) (f : Sec N) : Sec N :=
  ⟨c • f.val,(contDiff_const (c:=c)).smul (reg f)⟩

def deriv (u : V) : AddMonoid.End (Sec N) where
  toFun f := ⟨dd u f.val,ddSmooth u (reg f)⟩
  map_zero' := by
    apply Subtype.ext
    change dd u (0:Values N) = 0
    funext x
    rw [dd,fderiv_zero]
    rfl
  map_add' f g := Subtype.ext (ddAdd u (reg f) (reg g))

theorem weightAdd (c : ℂ) (f g : Sec N) : weight c (f+g) = weight c f + weight c g :=
  Subtype.ext (smul_add c f.val g.val)

theorem weightSub (c : ℂ) (f g : Sec N) : weight c (f-g) = weight c f - weight c g :=
  Subtype.ext (smul_sub c f.val g.val)

theorem weightLeft (c : ℂ) (f g : Sec N) : weight c f * g = weight c (f*g) :=
  Subtype.ext (smul_mul_assoc c f.val g.val)

theorem weightRight (c : ℂ) (f g : Sec N) : f * weight c g = weight c (f*g) :=
  Subtype.ext (mul_smul_comm c f.val g.val)

theorem twiceI (f : Sec N) : weight Complex.I (weight Complex.I f) = -f := by
  apply Subtype.ext
  change Complex.I • (Complex.I • f.val) = -f.val
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

theorem derivWeight (u : V) (c : ℂ) (f : Sec N) :
    deriv u (weight c f) = weight c (deriv u f) := by
  apply Subtype.ext
  change dd u (c • f.val) = c • dd u f.val
  funext x
  rw [dd,fderiv_const_smul ((reg f).differentiable (by simp) x)]
  rfl

theorem derivMul (u : V) (f g : Sec N) :
    deriv u (f*g) = f * deriv u g + deriv u f * g := Subtype.ext (ddMul u (reg f) (reg g))

variable {A : Forms N}

def coeff (a : smooth A) (u : V) : Sec N := ⟨A u,a u⟩

def nabla (a : smooth A) (u : V) : AddMonoid.End (Sec N) where
  toFun f := deriv u f + coeff a u * f
  map_zero' := by rw [map_zero,mul_zero,add_zero]
  map_add' f g := by rw [map_add,mul_add,add_add_add_comm]

theorem nablaEval (a : smooth A) (u : V) (f : Sec N) :
    nabla a u f = deriv u f + coeff a u * f := rfl

theorem nablaWeight (a : smooth A) (u : V) (c : ℂ) (f : Sec N) :
    nabla a u (weight c f) = weight c (nabla a u f) := by
  rw [nablaEval,nablaEval,derivWeight,weightRight,weightAdd]

def two (a : smooth A) (u v : V) : Sec N := ⟨field A u v,a.curve u v⟩

theorem realCommutator (a : smooth A) (u v : V) (f : Sec N) :
    nabla a u (nabla a v f) - nabla a v (nabla a u f) = two a u v * f := by
  have h : deriv u (deriv v f) = deriv v (deriv u f) := Subtype.ext (ddCommute (reg f) u v)
  have t : two a u v = deriv u (coeff a v)-deriv v (coeff a u) +
      (coeff a u * coeff a v - coeff a v * coeff a u) := rfl
  simp only [nablaEval,map_add,derivMul,t,h]
  noncomm_ring

end
end KSChern
