import KSFullGramForced

namespace KSGram
open KSFull KSClifford Finset
open scoped Matrix
noncomputable section

def pairSpace (u v : V6) := Submodule.span ℝ ({u,v} : Set V6)
def triSpace (u v w : V6) := Submodule.span ℝ ({u,v,w} : Set V6)
def fourSpace (u v w t : V6) := Submodule.span ℝ ({u,v,w,t} : Set V6)

theorem Ortho.unrestricted {u v : V6} (o : Ortho u v) :
    (∀ i : Positions, over (pairSpace u v) (pieces u v i)) ∧
    (∀ i, 0 < weights i) ∧ (∑ i, (weights i:ℝ) • sq4 (pieces u v i)) = zL ℝ :=
  ⟨fun i => overPair (o.commonPieces i),weightsPos,o.decomposition⟩

theorem Triple.outside {u v w : V6} (t : Triple u v w) :
    zL ℝ ∉ Submodule.span ℝ {T | ∃ X, over (triSpace u v w) X ∧ T=sq4 X} := by
  intro q
  apply t.exclusion
  refine Submodule.span_mono ?_ q
  rintro T ⟨X,h,rfl⟩
  refine ⟨X,⟨⟨h.1,h.restrict.a,h.b,h.test ?_ t.first,h.test ?_ t.second⟩,h.test ?_ t.three⟩,rfl⟩
  all_goals apply Submodule.subset_span; simp

theorem antiTrace {N : Type*} [Fintype N] [DecidableEq N] {P Y X : Mat ℝ N}
    (sq : P*P=1) (c : P*Y=Y*P) (h : P*X=-(X*P)) : (Y*X).trace = 0 := by
  have e : P * (Y * X) * P = -(Y*X) := by
    rw [←Matrix.mul_assoc,c,Matrix.mul_assoc Y,h,mul_neg,neg_mul,Matrix.mul_assoc Y,
      Matrix.mul_assoc X,sq,mul_one]
  have z := congrArg Matrix.trace e
  rw [Matrix.trace_mul_comm _ P,←Matrix.mul_assoc,sq,one_mul,Matrix.trace_neg] at z
  exact eq_zero_of_neg_eq z.symm

theorem twistSquare {u : V6} (a : vdot u u=1) : twist u * twist u = 1 := by
  rw [twist,Matrix.mul_assoc,←Matrix.mul_assoc B,←(vecNegative a).b,
    Matrix.mul_assoc (negVec u) B,quat.b.2,mul_neg,mul_one,mul_neg,(vecNegative a).skew.2,neg_neg]

theorem kernelPair (u v : V6) : twist v * twist u = -(mixed u v) := by
  rw [twist,twist,mixed,Matrix.mul_assoc,←Matrix.mul_assoc B,←(vecCommutes u).2.2.1,
      Matrix.mul_assoc (negVec u) B,quat.b.2,mul_neg,mul_one,mul_neg]

theorem twistsAnti {u v : V6} (a : vdot u v=0) : twist v*twist u=-(twist u*twist v) := by
  rw [kernelPair,kernelPair,mixed,mixed,vecAnti a]

theorem fixedPair {U : Submodule ℝ V6} {u v : V6} {X : M ℝ} (o : Ortho u v)
    (a : u ∈ U) (b : v ∈ U) (h : fixed U X) :
    mixed u v * X = X * mixed u v := by
  have j := pairCommutes (h.test a o.first) (h.test b o.second)
  rw [kernelPair,neg_mul,mul_neg,neg_inj] at j
  exact j

theorem Triple.ordinary {U : Submodule ℝ V6} {u v w : V6} (t : Triple u v w)
    (a : u ∈ U) (b : v ∈ U) (c : w ∈ U) {X : M ℝ} (h : fixed U X) :
    gap (mixed u v) A (sq4 X) = -(inner A X ^ 2) := by
  have j := pairCommutes (opposite (twistsAnti t.uw)) (opposite (twistsAnti t.vw))
  rw [kernelPair,neg_mul,mul_neg,neg_inj] at j
  have p := antiTrace (twistSquare t.three) j.symm (h.test c t.three)
  have k : symplectic (mixed u v) := t.toOrtho.window.sympMix
  have q : inner (mixed u v) X = 0 := by rw [inner,k.1,neg_mul,Matrix.trace_neg,p,neg_zero]
  rw [gapApply,ownCharge k h.1 (fixedPair t.toOrtho a b h),ownCharge quat.a h.1 h.a,q]
  ring

end
end KSGram
