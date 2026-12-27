import FirstPeakWeights
import FirstPeakPlace
import FirstSpecialize
import BReflection.OddResidue31

/-! The ratio D₈/D₁₀² descends to the original prime even when the scale does not. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing

theorem no_root (q : FirstPlaces) (hf : Odd (firstInertia q)) (d : peakK q) :
    30*d^2-50*d-3≠0 := by
  intro e
  obtain ⟨hy,odd⟩ := odd_labels q hf
  let sys : Unit → MvPolynomial Unit ℚ := fun _ => MvPolynomial.X ()^2-2860
  let x : Unit → peakK q := fun _ => 60*d-50
  have hx : ∀ j, MvPolynomial.aeval x (sys j)=0 := by
    intro j
    simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,x]
    linear_combination 120*e
  obtain ⟨p,hp,hd,z,hz,_⟩ := specialize_independent_labels (peakY q) hy odd sys
    (fun _ : Empty => 0) x hx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  have r := hz ()
  simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,sub_eq_zero] at r
  have s : IsSquare (algebraMap ℚ (AdjoinRoot p) (2860:ℚ)) := by
    refine ⟨z (),?_⟩
    rw [map_ofNat,←sq,r]
  have n := square_descends_odd_extension ℚ (AdjoinRoot p) hd _ s
  have m : IsSquare (2860:ℕ) := Rat.isSquare_natCast_iff.mp (by simpa only [Nat.cast_ofNat] using n)
  obtain ⟨u,hu⟩ := m
  rcases (show u≤53 ∨ 54≤u by omega) with lo|hi
  · have k := Nat.mul_le_mul lo lo
    omega
  have k := Nat.mul_le_mul hi hi
  omega

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem avoid_discriminant (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (ha : (inputAt (original K σ) ρ).a=1) (hd : A.valuation (inputAt (original K σ) ρ).d≤1) :
    let d := red A (inputAt (original K σ) ρ).d
    30*d^2-50*d-3≠0 := by
  let z := coordinate 2/(coordinate 0)^2
  have a : ρ^2*σ (coordinate 0)=1 := (source_grade σ ρ 0).symm.trans ha
  have d : (inputAt (original K σ) ρ).d=ρ^4*σ (coordinate 2) := source_grade σ ρ 2
  have e : σ z=(inputAt (original K σ) ρ).d := by
    unfold z
    rw [map_div₀,map_pow,d,div_eq_mul_inv,←inv_pow,inv_eq_of_mul_eq_one_left a]
    ring
  obtain ⟨u,hu⟩ := captures hs z (e.symm ▸ hd)
  rw [e] at hu
  dsimp only
  intro eq
  apply no_root q hf u
  apply (restrictResidue hs).injective
  rw [map_sub,map_sub,map_mul,map_mul,map_pow,hu,map_zero,map_ofNat,map_ofNat,map_ofNat]
  exact eq

#print axioms no_root
#print axioms avoid_discriminant
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
