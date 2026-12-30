import KSFullActiveRealization

namespace KSStalk
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift sector reset grid)
open KSDeck (V Γ Sec)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U)

variable {J : Type} (p : V) (φ : A →ₗ[ℂ] ℂ) (u : J → Sec A)

def field (x : V) (j : J) := φ ((u j).val (x+p))

omit [FiniteDimensional ℂ A] in
theorem regular : uniform (field p φ u) := by
  apply Eventually.of_forall
  intro x j
  have h : ContDiff ℂ ω (fun z : V => z+p) := contDiff_id.add contDiff_const
  exact KSDeck.available ((KSDeck.analytic (u j) φ).comp h) x

def scalar := mk (regular p φ u)

omit [FiniteDimensional ℂ A] in
theorem value (j : J) :
    proj j (scalar p φ u) = KSGerm.mk ((regular p φ u).one j) := rfl

theorem separator {u : A} (h : u ≠ 0) : ∃ ψ : A →ₗ[ℂ] ℂ, ψ u ≠ 0 := by
  by_contra! c
  apply h
  apply (Module.evalEquiv ℂ A).injective
  rw [map_zero]
  exact LinearMap.ext fun v => c v

def sectionAt (x : (grid A).Total) (m : Γ) : Sec A :=
  T.place m (x 0 (m,KSPlane.base) 3 3)

def top (x : (grid A).Total) : R Γ := scalar p φ (sectionAt T x)

theorem topAt (x : (grid A).Total) {F : V → A} (h : T.actual F x)
    (m : Γ) (q : m ∈ both p) :
    (sectionAt T x m).val p = T.U (m,0) (reset m p) (F (reset m p)) :=
  h.2 m p ((isJoint _ _).mp q)

end
end KSStalk