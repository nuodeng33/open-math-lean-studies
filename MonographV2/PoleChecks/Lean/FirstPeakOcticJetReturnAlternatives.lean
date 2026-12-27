import FirstPeakOcticJetDepthEstimates
import SecondPoleLinkPeakExtraDepthFast
import FirstPeakOcticRankAll
import FirstPeakRemaining

/-! Exclude the deep region at an original retained odd place, leaving the two affine charts or the strict intermediate region. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

open Semilinear.SecondPole
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem exclude (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (e : Eighth A (original K σ) ρ) (hq : retainedAway q)
    (ht : 1<A.valuation (Peak.inputAt (original K σ) ρ).t)
    (d : Deep A (targetAt (original K σ) ρ) (Peak.inputAt (original K σ) ρ) ρ) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have h := e.passage
  obtain ⟨x,D⟩ := rebase hc h.coefficient (Force.original_powers hc h) (h.model hc) e.d ht d
  obtain ⟨p,r,s,z⟩ := D.slopes hc
  exact DeepOctic.impossible (D.equations z) (D.estimates hc z)
    (D.gap p r s (Label.strict_gap hc hs hf hq e d))

theorem regions (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (e : Eighth A (original K σ) ρ) (hq : retainedAway q) :
    let w := Peak.inputAt (original K σ) ρ
    let y := targetAt (original K σ) ρ
    (Free A w ∧ Affine (red A w.x) (red A w.t) (red A w.c)) ∨
      ∃ o, Growth A y w o ∧ QuarticPole.Middle A w := by
  rcases zones hc hs hf e hq with u|⟨o,g,m|d⟩
  · exact .inl u
  · exact .inr ⟨o,g,m⟩
  exact False.elim (exclude hc hs hf e hq g.ht d)

#print axioms exclude
#print axioms regions
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! On the original octic chart the strict intermediate region is necessary. The two finite matrices are excluded by their integer identities. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Return
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual PencilTwist

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {σ : FirstEmb K} {q : FirstPlaces} {ρ : K}

def intermediate (A : ValuationSubring K) (σ : FirstEmb K) : Prop :=
  ∃ ρ o, Eighth A (original K σ) ρ ∧
    Growth A (targetAt (original K σ) ρ) (Peak.inputAt (original K σ) ρ) o ∧
    QuarticPole.Middle A (Peak.inputAt (original K σ) ρ)

theorem octic (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (e : Eighth A (original K σ) ρ) (hq : retainedAway q) :
    intermediate A σ := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  rcases Depth.regions hc hs hf e hq with ⟨_,a⟩|⟨o,g,t⟩
  · exact False.elim (no_affine a)
  exact ⟨ρ,o,e,g,t⟩

theorem alternatives [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hq : retainedAway q) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (hn : ¬packet A.valuation (original K σ)) :
    At31 tiedPoint ∨ At31 leadingPoint ∨ intermediate A σ := by
  rcases h.options31 hc hs hq ho hn with x|x|x
  · exact .inl x
  · exact .inr (.inl x)
  exact .inr (.inr (octic hc hs ho x.1 hq))

#print axioms octic
#print axioms alternatives
end Return
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
