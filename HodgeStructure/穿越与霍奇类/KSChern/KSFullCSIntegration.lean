import KSFullCSScale

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

open KSEnergy

structure ChartFamily (N S E W : Type*) [Fintype N] [DecidableEq N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] where
  deck : Deck N
  profile : S → Forms N
  unitary : ∀ c, Descends deck (profile c)
  action : S → M ℝ → E → S
  neutral : ∀ c J, action c J 0 = c
  gauge : ∀ c J, J*J = -1 → ∀ u, ∃ g : (Sec N)ˣ,
    compatible (unitary c).smoothness (unitary (action c J u)).smoothness J g
  evaluate : W →ₗ[ℝ] (T C → Colour N → ℝ)
  injective : Function.Injective evaluate
  residual : S → M ℝ → W
  contract : ∀ c Y t i, evaluate (residual c Y) t i =
    (Y * normalized (profile c) t i).trace

namespace ChartFamily
variable {S E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (H : ChartFamily N S E W)

def actual : ConnectionFamily (fun _ => Colour N) S (Ops N) E W where
  field c := normalized (H.profile c)
  skew c := skewNorm _
  continuous c := normContinuous (H.unitary c)
  transgress a b := normHomologous (H.unitary a) (H.unitary b)
  bar c := bar (H.unitary c).smoothness
  symbol := scaled N
  square c J _ := normalizedSymbol (H.unitary c) J
  multiplication c J _ := normalizedZero (H.unitary c) J
  action := H.action
  neutral := H.neutral
  conjugate c J h u := by
    obtain ⟨g,p⟩ := H.gauge c J h u
    exact ⟨frameChange g,barConjugate p⟩
  evaluation := H.evaluate
  separates := H.injective
  residual := H.residual
  contract := H.contract

theorem connectionTerms :
    (∀ a b, homologous (curv (H.actual.field a)) (curv (H.actual.field b))) ∧
    (∀ c J, H.actual.symbol (H.actual.bar c J * H.actual.bar c J) = 0 →
       H.actual.bar c J * H.actual.bar c J = 0) ∧
    (∀ c J t i, H.actual.symbol (H.actual.bar c J * H.actual.bar c J) t i =
       antiPart J (H.actual.field c t i)) ∧
    ∀ c J, J*J = -1 → ∀ u, ∃ g : (Ops N)ˣ,
       H.actual.bar (H.action c J u) J = (g:Ops N) * H.actual.bar c J * (g⁻¹ : (Ops N)ˣ) := by
  refine ⟨fun a b => normHomologous (H.unitary a) (H.unitary b),
    fun c J => normalizedZero (H.unitary c) J,fun c J => normalizedSymbol (H.unitary c) J,?_⟩
  intro c J j u
  obtain ⟨g,p⟩ := H.gauge c J j u
  exact ⟨frameChange g,barConjugate p⟩

end ChartFamily

end
end KSChern
