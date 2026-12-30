import KSFullRatBundle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section
variable {P : M32} {Z : KSFull.Mat}

theorem omegaNZ : omega2 ≠ 0 := by
  rw [omega2]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem uniqueDifference {f g : P.Space → ℂ} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ x, Complex.exp (f x) = Complex.exp (g x)) :
    ∃ a, ∀ x, f x = g x + a := by
  let a := f 0 - g 0
  have ha : Complex.exp a = 1 := by unfold a; rw [Complex.exp_sub,e 0,
    div_self (Complex.exp_ne_zero _)]
  have k : f = fun x => g x + a := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq hf (hg.add continuous_const) _ 0
    · simp
    funext x
    exact Subtype.ext (show Complex.exp (f x) = Complex.exp (g x+a) from
        by rw [Complex.exp_add,ha,mul_one,e])
  exact ⟨a,fun x => congrFun k x⟩

theorem continuousLog {f : P.Space → ℂ} (hf : Continuous f) (e : ∀ x, f x ≠ 0) :
    ∃ g : P.Space → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = f x := by
  let F : ContinuousMap P.Space ℂ := ⟨f,hf⟩
  obtain ⟨L,⟨_,h⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (a₀:=0) (e₀:=Complex.log (f 0)) (Complex.exp_log (e 0)) e
  exact ⟨L,L.continuous,fun x => congrFun h x⟩

theorem noPeriodChange (h : atPoint P (overR Z)) {f : P.Space → ℂ} (hf : Continuous f)
    (e : ∀ x, f x ≠ 0)
    (k : ∀ x a, f (x+deck P a) = factor P Z a x * f x) :
    Z = 0 := by
  obtain ⟨g,c,r⟩ := continuousLog hf e
  have p (a : Lattice) : ∃ t, ∀ x, g (x+deck P a) =
      exponent P Z a x * omega2 + g x + t := by
    apply uniqueDifference (c.comp (continuous_id.add continuous_const))
      (((exponentAnalytic P Z a).continuous.mul continuous_const).add c)
    intro x
    change Complex.exp (g (x+deck P a)) = Complex.exp (exponent P Z a x * omega2 + g x)
    rw [Complex.exp_add,r,r,k]
    rfl
  ext i j
  let a := unitCoord i
  let b := unitCoord j
  obtain ⟨u,ku⟩ := p a
  obtain ⟨v,kv⟩ := p b
  have z := alternatingDelta h a b 0
  rw [cupPair h.1,cupOnUnit h.1 i j] at z
  push_cast at z
  have d : (Z i j:ℂ) * omega2 = 0 := by
    rw [←z]
    have s := kv (0 + deck P a)
    rw [add_right_comm] at s
    linear_combination (ku (0+deck P b)) - s - ku 0 + kv 0
  have h0 := (mul_eq_zero.mp d).resolve_right omegaNZ
  exact_mod_cast h0

end
end KSGram
