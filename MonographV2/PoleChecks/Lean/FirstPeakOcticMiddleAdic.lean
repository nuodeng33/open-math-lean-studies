import FirstPeakScalar
import FirstPeakOcticParity
import FirstPeakTenthSigns
import FirstPeakOcticMiddleRaw
import FirstPeakOcticMiddleLift

/-! The actual auxiliary discriminant and the next-order lift obstruction. The coefficient of the second column is read from the original even labels before reducing the direction system. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open MF25.ReflectionSixthPacket.Chart
namespace Octic

open IsLocalRing PencilTwist
namespace Critical
open Residual Residual.Middle
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

def targetColumn (Y : K[X]) :=
  Y.coeff 26-7*Y.coeff 30*Y.coeff 28/8+35*(Y.coeff 30)^3/128

theorem size_target {x : AffineB.Fiber (target K dst₁)}
    (hc : CenteredAtZero A.valuation) (h : Passage A.valuation x ρ) :
    A.valuation (targetColumn (targetAt x ρ))=A.valuation ρ^6 := by
  let P0 : MvPolynomial (Fin 31) ℚ :=
    128*MvPolynomial.X 26-112*MvPolynomial.X 30*MvPolynomial.X 28+35*MvPolynomial.X 30^3
  have hn : P0≠0 := by
    intro eq
    have v := congrArg (MvPolynomial.aeval (fun i : Fin 31 => if i=26 then (1:ℚ) else 0)) eq
    norm_num [P0] at v
  have hz := (map_ne_zero_iff _ (IsFractionRing.injective (P 31) (L 31))).mpr hn
  have at0 := hc.unit _ hz
  simp only [P0,map_mul,map_sub,map_pow,map_ofNat,map_add] at at0
  let B := 128*constants K 26-112*constants K 30*constants K 28+35*constants K 30^3
  have b : A.valuation B=1 := at0
  have even (i : Fin 31) (d : i.val%2=0) :
      (targetAt x ρ).coeff i.val=ρ^(32-i.val)*constants K i := by
    rw [h.coefficient,target,StagesB.scale,dst₁,d,pow_zero,mul_one]
  let Y := targetAt x ρ
  have eq : 128*targetColumn Y=ρ^6*B := by
    have y6 : Y.coeff 26=ρ^6*constants K 26 := even 26 (by decide)
    have y4 : Y.coeff 28=ρ^4*constants K 28 := even 28 (by decide)
    have y2 : Y.coeff 30=ρ^2*constants K 30 := even 30 (by decide)
    rw [targetColumn,y6,y4,y2]
    unfold B
    ring
  have n : A.valuation 128=1 := by simpa using hc.integer_unit 128 (by decide)
  have s := congrArg A.valuation eq
  rwa [map_mul,map_mul,map_pow,n,b,one_mul,mul_one] at s

theorem not_resonant (hs : supports A.valuation q σ) (hq : retainedAway q)
    (h : Passage A.valuation (original K σ) ρ) (hd : (inputAt (original K σ) ρ).d=1) :
    A.valuation (inputAt (original K σ) ρ).g≠A.valuation ρ^3 := by
  let w := inputAt (original K σ) ρ
  let φ := firstMap σ
  obtain ⟨_,_,d,_,g,_⟩ := source_signed
  have e : ρ^4*φ sourceRows.d=1 := (source_grade σ ρ 2).symm.trans hd
  have eg : w.g=ρ^7*φ sourceRows.G := source_grade σ ρ 4
  let c := sourceRows.d⁻¹*sourceRows.G
  have sign : fractionSign P31 c= -c := by unfold c;rw [map_mul,map_inv₀,d,g,mul_neg]
  have id : w.g=ρ^3*φ c := by
    unfold c
    rw [map_mul,map_inv₀,inv_eq_of_mul_eq_one_left e,eg]
    ring
  change A.valuation w.g≠_
  rw [id,map_mul,map_pow]
  intro a
  have k := mul_left_cancel₀ (pow_ne_zero 3 (A.valuation.ne_zero_iff.mpr h.nz))
    (a.trans (mul_one _).symm)
  exact (small_source hs hq sign (show firstMap σ c=φ c from rfl) k.le).ne k

variable [CharZero (ResidueField A)]

theorem determinant (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (hd : (inputAt (original K σ) ρ).d=1)
    (hp : let w := inputAt (original K σ) ρ
          A.valuation (w.t^3/w.c^2)≤1) :
    let w := inputAt (original K σ) ρ
    Middle.D (red A (w.t^3/w.c^2)) 1≠0 := by
  let w := inputAt (original K σ) ρ
  let z := coordinate 6^3/coordinate 8^2
  have a : w.t=ρ^8*σ (coordinate 6) := source_grade σ ρ 6
  have b : w.c=ρ^12*σ (coordinate 8) := source_grade σ ρ 8
  have nz : ρ≠0 := by
    have e : ρ^4*σ (coordinate 2)=1 := (source_grade σ ρ 2).symm.trans hd
    intro t
    rw [t,zero_pow (by decide),zero_mul] at e
    exact zero_ne_one e
  have d : σ z=w.t^3/w.c^2 := by
    unfold z
    rw [map_div₀,map_pow,map_pow,a,b,mul_pow,mul_pow,←pow_mul,←pow_mul]
    exact (mul_div_mul_left _ _ (pow_ne_zero 24 nz)).symm
  have h : A.valuation (σ z)≤1 := by rw [d];exact hp
  obtain ⟨v,hv⟩ := captures hs z h
  rw [d] at hv
  intro _ e
  have c : v^2*9+40=0 := by
    apply (restrictResidue hs).injective
    rw [map_add,map_mul,map_pow,hv,map_ofNat,map_ofNat,map_zero]
    unfold Middle.D at e
    linear_combination 18*e
  apply Tenth.normAt q hf (3*v) 0 40 (by decide)
  norm_num
  linear_combination c

theorem no_lift (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hq : retainedAway q)
    (h : Passage A.valuation (original K σ) ρ) (hd : (inputAt (original K σ) ρ).d=1)
    (μ δ : K) (dn : δ≠0)
    (a b f s x u e p : ResidueField A)
    (hit : let w := inputAt (original K σ) ρ
           let Y := targetAt (original K σ) ρ
           let β := (μ*w.g)^2/targetColumn Y/δ^2
           A.valuation β≤1 ∧ A.valuation (μ/δ)≤1 ∧
           Lift a b f s x u e (red A (μ/δ)) (red A β) p ∧
           (a≠0 ∨ b≠0 ∨ f≠0 ∨ s≠0 ∨ x≠0 ∨ u≠0 ∨ e≠0 ∨ red A (μ/δ)≠0 ∨ red A β≠0)) :
    False := by
  let v := A.valuation
  let w := inputAt (original K σ) ρ
  let Y := targetAt (original K σ) ρ
  let B := (μ*w.g)^2/targetColumn Y/δ^2
  obtain ⟨vB,vh,sys,non⟩ := hit
  obtain ⟨en,_,bn⟩ := active_lift sys non
  have em : v (μ/δ)=1 := unit_read (reads.of_le vh) en
  have eq : v B=1 := unit_read (reads.of_le vB) bn
  have vz : v μ=v δ := (div_eq_one_iff_eq (v.ne_zero_iff.mpr dn)).mp
    (by rwa [map_div₀] at em)
  have ve : v (targetColumn Y)=v ρ^6 := size_target hc h
  have n := v.ne_zero_iff.mpr h.nz
  have m := pow_ne_zero 2 (v.ne_zero_iff.mpr dn)
  have k : v w.g^2=v ρ^6 := by
    unfold B at eq
    rw [map_div₀,map_div₀,map_pow,map_mul,map_pow,ve,vz,mul_pow] at eq
    have r := (div_eq_one_iff_eq m).mp eq
    exact mul_left_cancel₀ m ((div_eq_iff (pow_ne_zero _ n)).mp r)
  apply not_resonant hs hq h hd
  apply (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp
  exact k.trans (pow_mul _ 3 2)

#print axioms size_target
#print axioms not_resonant
#print axioms determinant
#print axioms no_lift
end Critical
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
