import KSFullLiveSupport

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm Set MeasureTheory

abbrev V := KSGerm.V
abbrev I := KSGerm.I

def plane (x : V) := x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0

theorem planeZero : plane 0 := ⟨rfl,rfl,rfl,rfl⟩


def nice (F : V → ℂ) := ContDiff ℝ ∞ F ∧ Differentiable ℂ F
theorem nice.fromHol {F : V → ℂ} (h : ContDiff ℂ ω F) : nice F :=
  ⟨(h.of_le (by simp)).restrict_scalars ℝ,h.differentiable (by simp)⟩
theorem nice.add {F G : V → ℂ} (h : nice F) (t : nice G) : nice (F+G) :=
  ⟨h.1.add t.1,h.2.add t.2⟩
theorem nice.mul {F G : V → ℂ} (h : nice F) (t : nice G) : nice (F*G) :=
  ⟨h.1.mul t.1,h.2.mul t.2⟩
theorem nice.neg {F : V → ℂ} (h : nice F) : nice (-F) := ⟨h.1.neg,h.2.neg⟩
theorem nice.comp {F : V → ℂ} {A : V → V} (h : nice F) (e : ContDiff ℂ ω A) :
    nice (F ∘ A) := ⟨h.1.comp ((e.of_le (by simp)).restrict_scalars ℝ),
      h.2.comp (e.differentiable (by simp))⟩
theorem nice.sum {J : Type} [Fintype J] (F : J → V → ℂ) (h : ∀ i, nice (F i)) :
    nice (fun x => ∑ i, F i x) :=
  ⟨ContDiff.sum fun i _ => (h i).1,Differentiable.fun_sum fun i _ => (h i).2⟩

theorem available {F : V → ℂ} (h : nice F) (x : V) :
    goodAt F x :=
  ⟨h.1.contDiffAt,h.2 x⟩

theorem smooth (i : I) {F : V → ℂ} (h : nice F) :
    ContDiff ℝ ∞ (integral i F) := by
  have c : ContDiffOn ℝ ∞ (along i F).uncurry (univ ×ˢ uIcc (0:ℝ) 1) :=
    fun x _ => (smoothAt i F _ _ (available h _)).contDiffWithinAt
  have p : ContDiffOn ℝ ∞ (integral i F) univ :=
    ContDiffOn.parametric_intervalIntegral (n:=⊤) isOpen_univ c
  exact contDiffOn_univ.mp p

theorem identity (i : I) {F : V → ℂ} (h : nice F) (x : V) :
    x i * integral i F x = F x - F (clip i x) :=
  exactAt i F x fun _ _ => available h _

theorem division (i : I) {F : V → ℂ} (h : nice F) :
    nice (integral i F) := by
  refine ⟨smooth i h,?_⟩
  intro x
  refine KSGerm.extend i _ x (smooth i h).contDiffAt (Eventually.of_forall ?_)
  intro y e
  have nz : axis i y ≠ 0 := e
  have u := (((h.2.sub (h.2.comp (clip i).differentiable)) y).mul
    ((axis i).differentiable.differentiableAt.inv nz))
  apply u.congr_of_eventuallyEq
  filter_upwards [(axis i).continuous.continuousAt.eventually_ne nz] with t k
  change integral i F t = (F t - F (clip i t)) * (axis i t)⁻¹
  rw [←div_eq_mul_inv]
  exact (eq_div_iff k).mpr ((mul_comm _ _).trans (identity i h t))

def scalar : Subring (V → ℂ) where
  carrier := {F | nice F}
  one_mem' := nice.fromHol contDiff_const
  zero_mem' := nice.fromHol contDiff_const
  add_mem' := fun a b => nice.add a b
  mul_mem' := fun a b => nice.mul a b
  neg_mem' := fun a => nice.neg a

abbrev R := ↥scalar

theorem whole (p : R) : nice p.val := p.property

def X (i : I) : R := ⟨fun x => x i,nice.fromHol (axis i).contDiff⟩

def pull (A : V → V) (e : ContDiff ℂ ω A) : R →+* R where
  toFun p := ⟨p.val ∘ A,(whole p).comp e⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem monic (i : I) (p : R) (e : X i * p = 0) : p=0 := by
  apply Subtype.ext
  funext x
  refine nearEqual i p.val x ((whole p).2 x).continuousAt ?_
  filter_upwards with y h
  have q : y i * p.val y = 0 := congrArg (fun a : R => a.val y) e
  exact (mul_eq_zero.mp q).resolve_left h

end
end KSDeck