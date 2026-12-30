import KSFullTensor

namespace KSTorus
open KSClifford KSEnergy KSFull
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev M32 := Mark C

def origin {d : ℚ} (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) : M32 :=
  let e := (starting d x y hx hy h).1
  ⟨periodV ℝ d x y,(fibre ℝ).complex _ _ e.1 e.2.1 e.2.2⟩

def endMark (x y : VR) (f : (fibre ℝ).orthonormal x y) : M32 :=
   ⟨(fibre ℝ).rotation x y,(fibre ℝ).complex _ _ f.1 f.2.1 f.2.2⟩

def polarized (P : M32) :=
  CompactSpace (T C) ∧ ConnectedSpace (T C) ∧ T2Space (T C) ∧
  SecondCountableTopology (T C) ∧ LieAddGroup 𝓘(ℂ,P.Space) ω (T C) ∧
  Module.finrank ℂ P.Space = 16 ∧ Function.Surjective P.exp ∧
  (∀ v, P.exp v = 0 ↔ ∃ a : C → ℤ, P.home (lattice a) = v) ∧
  ∃ Z, P.Riemann Z ∧ ∀ x y, P.bilan Z x y = P.form Z x y

theorem sixteen (P : M32) {H : QMat} (h : Polar P.J (base ℝ H)) : polarized P := by
  obtain ⟨a,b,c,d,e,g,k,m⟩ := P.complexTorus
  obtain ⟨_,_,Z,_,hz⟩ := P.rationalRiemann (A:=H) h
  have r : Module.finrank ℂ P.Space = 16 := by
    have c32 : Fintype.card C = 32 := by decide
    change 2 * Module.finrank ℂ P.Space = Fintype.card C at g
    omega
  exact ⟨a,b,c,d,e,r,k,m,Z,hz,fun _ _ => rfl⟩

theorem allPeriods {d : ℚ} (hd : 0 < d) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) :
    polarized (origin x y hx hy h) := by
  obtain ⟨P,t⟩ := (allPolar hd x y hx hy h).2
  exact sixteen _ (H:=P) t

theorem realQuartic (w : FourWord) : scales (R (actual.operator w))
    ((actual.multiplier w:ℝ)^2) (zL ℝ) := by
  change scales (base ℝ (actual.operator w)) _ _
  rw [←liftOperator,←liftMultiplier,overField]
  exact (fibre ℝ).scaleCombination _ _ _

theorem clearedQuartic (w : FourWord) {Z : KSClifford.Mat ℤ C} {r : ℕ}
    (hz : Q Z = (r:ℚ) • actual.operator w) :
    scales (Q Z) ((r:ℚ)^4 * actual.multiplier w^2) targetQ ∧
    scales (R (Q Z)) ((r:ℝ)^4 * (actual.multiplier w:ℝ)^2) (zL ℝ) := by
  constructor
  · rw [hz]
    exact scaleWeight (rationalQuartic _) _
  rw [liftClear hz]
  exact scaleWeight (realQuartic _) _

end
end KSTorus
