import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Degree32Fiber

/-- Echelon representative of the degree-eight generator. -/
def p8 (x g U V K : ℝ) : ℝ :=
  (x^4 + g*x^3)^2 + U*x^6 + (V+g*U)*x^5 + K*x^3

theorem normalize8 (x g a b c d : ℝ) :
    (x^4+g*x^3+a*x^2+b*x)*(x^4+g*x^3+c*x^2+d*x) =
    p8 x g (a+c) (b+d) (a*d+b*c-g*(a*c+g*(b+d))) +
      (a*c+g*(b+d))*(x^4+g*x^3) + b*d*x^2 := by
  unfold p8; ring

/-- Fixing a-c=1 gives an everywhere-defined rational section. -/
theorem all_effective_coefficients (g U V K : ℝ) :
    ∃ a b c d : ℝ, a+c=U ∧ b+d=V ∧ a*d+b*c-g*(a*c+g*(b+d))=K := by
  let a := (U+1)/2
  let c := (U-1)/2
  let D := U*V - 2*K - 2*g*(a*c+g*V)
  refine ⟨a,(V+D)/2,c,(V-D)/2,?_,?_,?_⟩ <;> dsimp [a,c,D] <;> ring

def scale {n : ℕ} (w : Fin n → ℕ) (t : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => t^(w i) * z i

/-- A nontrivial point in the zero fiber of a positive-weight homogeneous
map carries a nonzero radial tangent in the Jacobian kernel. -/
theorem radial_kernel {n m : ℕ} (w : Fin n → ℕ) (v : Fin m → ℕ)
    (hw : ∀ i, 0 < w i) (F : (Fin n → ℝ) → (Fin m → ℝ))
    (hom : ∀ t z, F (scale w t z) = scale v t (F z))
    (z : Fin n → ℝ) (hz : z ≠ 0) (hf : F z = 0)
    (J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (hJ : HasFDerivAt F J z) :
    ∃ h ≠ 0, J h = 0 := by
  let h : Fin n → ℝ := fun i => (w i : ℝ) * z i
  have h1 : scale w 1 z = z := by funext i; simp [scale]
  have dh : HasDerivAt (fun t => scale w t z) h 1 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [scale, h] using (hasDerivAt_pow (w i) (1:ℝ)).mul_const (z i)
  have hJ' : HasFDerivAt F J (scale w 1 z) := by rwa [h1]
  have comp := hJ'.comp_hasDerivAt 1 dh
  have flat : F ∘ (fun t => scale w t z) = fun _ => 0 := by
    funext t i
    simp [hom, hf, scale]
  rw [flat] at comp
  refine ⟨h,?_,?_⟩
  · intro e
    apply hz
    funext i
    have eq := congrFun e i
    change (w i : ℝ) * z i = 0 at eq
    exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast (hw i).ne')
  · exact comp.unique (hasDerivAt_const _ _)

#print axioms normalize8
#print axioms all_effective_coefficients
#print axioms radial_kernel

private noncomputable def dilation {n} (w : Fin n → ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => ((2:ℝ)^(w i)) • ContinuousLinearMap.proj i)

/-- At the origin a target weight absent from the source forces an entire
zero Jacobian row. Unlike an isolated-fiber degree argument this also
applies to nonproper maps. -/
theorem missing_weight {n m} (w : Fin n → ℕ) (v : Fin m → ℕ)
    (F : (Fin n → ℝ) → (Fin m → ℝ))
    (hom : ∀ t z, F (scale w t z) = scale v t (F z))
    (J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (hJ : HasFDerivAt F J 0)
    (j : Fin m) (hmiss : ∀ i, w i ≠ v j) (z : Fin n → ℝ) : J z j = 0 := by
  have atZero : HasFDerivAt F J ((dilation w) 0) := by simpa using hJ
  have h1 := atZero.comp (0 : Fin n → ℝ) ((dilation w).hasFDerivAt (x:=0))
  have h2 := ((dilation v).hasFDerivAt (x:=F 0)).comp (0 : Fin n → ℝ) hJ
  have eq : F ∘ dilation w = dilation v ∘ F := by
    funext x; exact hom 2 x
  rw [eq] at h1
  have intertwine := h1.unique h2
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have item (i : Fin n) : J (e i) j = 0 := by
    have de : dilation w (e i) = (2:ℝ)^(w i) • e i := by
      funext k; by_cases hk : k=i
      · subst k; rfl
      · simp [dilation, e, hk]
    have val := congrFun (congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) => L (e i)) intertwine) j
    change J (dilation w (e i)) j = (2:ℝ)^(v j) * J (e i) j at val
    rw [de, map_smul] at val
    change (2:ℝ)^(w i) * J (e i) j = (2:ℝ)^(v j) * J (e i) j at val
    have distinct : (2:ℝ)^(w i) ≠ 2^(v j) :=
      fun hh => hmiss i ((pow_right_strictMono₀ (by norm_num : 1 < (2:ℝ))).injective hh)
    have zero : ((2:ℝ)^(w i)-2^(v j)) * J (e i) j = 0 := by rw [sub_mul, val, sub_self]
    exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr distinct)
  have expansion : z = ∑ i, z i • e i := by
    funext k; simp [e, Pi.single_apply, Finset.sum_apply]
  rw [expansion, map_sum]
  simp [Finset.sum_apply, item]

#print axioms missing_weight
end Degree32Fiber
