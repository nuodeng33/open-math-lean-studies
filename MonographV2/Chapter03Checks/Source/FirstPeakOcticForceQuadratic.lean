import FirstPeakDiscriminant
import FirstPeakScalar

/-! The homogeneous quadratic in the signed target coefficient has full norm, even at an infinite half-difference. Its possible finite roots would require a square root of three in the original residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing PencilTwist
theorem no3 (q : FirstPlaces) (hf : Odd (firstInertia q)) (d : peakK q) :
    d^2≠3 := by
  intro e
  obtain ⟨hy,odd⟩ := odd_labels q hf
  let sys : Unit → MvPolynomial Unit ℚ := fun _ => MvPolynomial.X ()^2-3
  let x : Unit → peakK q := fun _ => d
  have hx : ∀ j, MvPolynomial.aeval x (sys j)=0 := by
    intro j
    simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,x]
    linear_combination e
  obtain ⟨p,hp,hd,z,hz,_⟩ := specialize_independent_labels (peakY q) hy odd sys
    (fun _ : Empty => 0) x hx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  have r := hz ()
  simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,sub_eq_zero] at r
  have s : IsSquare (algebraMap ℚ (AdjoinRoot p) (3:ℚ)) := by
    refine ⟨z (),?_⟩
    rw [map_ofNat,←sq,r]
  have n := square_descends_odd_extension ℚ (AdjoinRoot p) hd _ s
  have m : IsSquare (3:ℕ) := Rat.isSquare_natCast_iff.mp (by simpa only [Nat.cast_ofNat] using n)
  obtain ⟨u,hu⟩ := m
  rcases (show u≤1 ∨ 2≤u by omega) with lo|hi
  · have k := Nat.mul_le_mul lo lo
    omega
  have k := Nat.mul_le_mul hi hi
  omega



variable {K : Type} [Field K] {A : ValuationSubring K} [CharZero (ResidueField A)]

theorem exact_size {x : K}
    (hx : A.valuation x≤1 → (red A x+3)^2≠3) :
    A.valuation (x^2+6*x+6)=max 1 (A.valuation x)^2 := by
  have one : reads A 1 1 := ⟨(map_one _).le,red_one _⟩
  have six : reads A 6 6 := by convert (one.twice.twice.add one.twice) using 1 <;> ring
  rcases le_or_gt (A.valuation x) 1 with h|h
  · rw [max_eq_left h,one_pow,sq]
    let a := reads.of_le h
    apply unit_read (((a.mul a).add (six.mul a)).add six)
    intro e
    apply hx h
    linear_combination e
  have z : A.valuation x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ h
  have n : x≠0 := A.valuation.pos_iff.mp (zero_lt_one.trans h)
  have a := reads.of_lt z
  have b := unit_read ((one.add (six.mul a)).add ((six.mul a).mul a))
    (by simp)
  rw [show x^2+6*x+6=x^2*(1+6*x⁻¹+6*x⁻¹*x⁻¹) by field_simp,
    map_mul,b,mul_one,map_pow,max_eq_right h.le]

variable [CharZero K] [Algebra PencilField K] {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem physical_size (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (hd : (inputAt (original K σ) ρ).d=1) :
    let x := (inputAt (original K σ) ρ).x
    A.valuation (x^2+6*x+6)=max 1 (A.valuation x)^2 := by
  let z := coordinate 5/coordinate 2
  let x := (inputAt (original K σ) ρ).x
  have d : ρ^4*σ (coordinate 2)=1 := (source_grade σ ρ 2).symm.trans hd
  have a : x=ρ^4*σ (coordinate 5) := source_grade σ ρ 5
  have e : σ z=x := by
    unfold z
    rw [map_div₀,a,div_eq_mul_inv,inv_eq_of_mul_eq_one_left d,mul_comm]
  apply exact_size
  intro ht
  have k : A.valuation (σ z)≤1 := by rw [e];exact ht
  obtain ⟨u,hu⟩ := captures hs z k
  rw [e] at hu
  intro eq
  apply no3 q hf (u+3)
  apply (restrictResidue hs).injective
  rw [map_pow,map_add,hu,map_ofNat]
  exact eq

#print axioms no3
#print axioms exact_size
#print axioms physical_size
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
