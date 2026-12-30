import KSFullCSDerivative

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

variable {A B : Forms N}

def comparison (A B : Forms N) (g : Values N) := ∀ u, B u * g + dd u g = g * A u

theorem differentiated (a : smooth A) (b : smooth B) {g : Values N} (h : comparison A B g)
    (e : ContDiff ℝ ∞ g) (u v : V) :
    dd u (B v)*g =
      dd u g * A v + g * dd u (A v) - B v * dd u g - dd u (dd v g) := by
  have t := congrArg (dd u) (h v)
  rw [ddAdd (f:=B v*g) u ((b v).mul e) (ddSmooth v e),ddMul _ (b v) e,ddMul _ e (a v)] at t
  have k := eq_sub_of_add_eq t
  rw [add_comm (dd u g * A v),sub_right_comm _ (B v * dd u g),←k]
  abel

theorem comparisonField (a : smooth A) (b : smooth B) {g : Values N}
    (h : comparison A B g) (e : ContDiff ℝ ∞ g) (u v : V) :
    field B u v * g = g * field A u v := by
  have p (w) : dd w g = g*A w - B w*g := eq_sub_of_add_eq' (h w)
  rw [field,field,exterior,exterior,add_mul,sub_mul,differentiated a b h e u v,
     differentiated a b h e v u]
  have t := ddCommute e u v
  rw [show dd v (dd u g) = dd u (dd v g) from t.symm]
  generalize dd u (dd v g) = D
  rw [p u,p v,bracket,bracket]
  noncomm_ring

def translate {W : Type*} (z : V) (f : V → W) : V → W := fun x => f (x+z)

theorem ddTranslate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (e : ContDiff ℝ ∞ f) (u z : V) :
    dd u (translate z f) = translate z (dd u f) := by
  funext x
  have h : HasFDerivAt (translate z f) (fderiv ℝ f (x+z)) x := by
    have p := ((hasFDerivAt_id (𝕜:=ℝ) x).add_const z)
    have r := (e.differentiable (by simp) (x+z)).hasFDerivAt
    exact r.comp x p
  rw [dd,h.fderiv]
  rfl

def shifted (z : V) (A : Forms N) : Forms N where
  toFun v := translate z (A v)
  map_add' u v := by rw [map_add]; rfl
  map_smul' t u := by rw [map_smul,RingHom.id_apply]; rfl

omit [Fintype N] [DecidableEq N] in
theorem shiftedAt (z : V) (A : Forms N) (u x : V) :
    shifted z A u x = A u (x+z) := rfl

omit [DecidableEq N] in
theorem shiftedSmooth (s : smooth A) (z : V) : smooth (shifted z A) :=
  fun u => (s u).comp (contDiff_id.add contDiff_const)

theorem shiftedField (s : smooth A) (z u v x : V) :
    field (shifted z A) u v x = field A u v (x+z) := by
  change (dd u (translate z (A v)) - dd v (translate z (A u)) +
     bracket (translate z (A u)) (translate z (A v))) x = _
  rw [ddTranslate (s v),ddTranslate (s u)]
  rfl

end
end KSChern
