import KSFullSmoothPrimitive
import KSFullCSScale

namespace KSPull
open KSSmooth KSSeed KSDegree KSChern KSClifford
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

structure Map where
  π : KSChern.V →L[ℝ] Pair
  labels : (KSFull.C → ℤ) →+ Period
  base : ∀ a, π (KSTorus.lattice a) = displacement (labels a)

def put : (Fin 2 → Fin 2 → ℂ) →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap {
    toFun f := Matrix.of f
    map_add' := by intro x y; rfl
    map_smul' := by intro r x;rfl }

def entry (i j : Fin 2) : R2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun f := f i j
    map_add' := by intro x y; rfl
    map_smul' := by intro r x;rfl }

theorem unpack {f : Pair → R2} (h : regular f) : ContDiff ℝ ∞ f :=
  put.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h i j)

theorem derivativeEntry {f : Pair → R2} (h : regular f) (x u : Pair) :
    fderiv ℝ f x u = diff f x u := by
  ext i j
  have t := ((entry i j).hasFDerivAt.comp x
       ((unpack h).differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun T => (T : Pair →L[ℝ] ℂ) u) t).symm

variable (M : Map)

theorem directional {f : Pair → R2} (h : regular f) (x u : KSChern.V) :
    dd u (fun z => f (M.π z)) x = diff f (M.π x) (M.π u) := by
  have t := ((((unpack h).differentiable (by simp) (M.π x)).hasFDerivAt).comp x
    M.π.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ M.π) x u = _
  exact (congrArg (fun F : KSChern.V →L[ℝ] R2 => F u) t).trans
    (derivativeEntry h (M.π x) (M.π u))

variable {T : Period → Pair → R2} {g : Pair → R2} {L : LatticeMap} {p q : ℤ}

theorem regularDeck (a : KSFull.C → ℤ) :
    ContDiff ℝ ∞ (fun z => transition L p q (M.labels a) (M.π z)) :=
  (unpack (transitionSmooth _ _ _ _)).comp M.π.contDiff

theorem unitary (U : R2) (p : Uᴴ * U = 1) : IsUnit U :=
  ⟨⟨U,Uᴴ,mul_eq_one_comm.mp p,p⟩,rfl⟩

def deck (c : Change T g L p q) : Deck (Fin 2) where
  change a z := transition L p q (M.labels a) (M.π z)
  regular := regularDeck M
  invertible a z := unitary _ (c.metric _ _)
  cocycle a b x := by rw [map_add,M.base,map_add,c.law]

end
end KSPull