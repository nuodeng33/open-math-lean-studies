import FirstPoleConst
import FirstPoleScalarTri
import FirstPoleFrame

/-! The two highest normalized equations determine the residues
of the linear displacement and the adjusted constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2050000
set_option maxRecDepth 23500

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {D : IntermediateField ℚ (ResidueField A)}

theorem first_offsets (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r)
    (hW : tracked A (parameter K) D (secW (AffineB.F x.val) (origInput x.val)))
    (hp8 : view A (parameter K) (pOf (AffineB.F x.val)
       (sectionT (AffineB.F x.val) (origInput x.val))) 8∈D)
    (hp11 : view A (parameter K) (pOf (AffineB.F x.val)
       (sectionT (AffineB.F x.val) (origInput x.val))) 11∈D) :
    let w := origInput x.val
    let h := (secW (AffineB.F x.val) w).coeff 2/2
    let τ := parameter K
    known A τ D 0 h ∧ known A τ D 0 (w.c-h*w.s) ∧ known A τ D 1 w.r := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let τ := parameter K
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have h9 : (pOf Y T).coeff 9 = (vOf Y T).coeff 6 * (pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have low (j : ℕ) (hj : 8<j) :
      (Y %ₘ dFactor T W w.t w.c w.s w.r).coeff j = 0 := by
    change (Y%ₘsecD Y w).coeff j=0
    have orig : secD Y w = AffineB.twelfth x.val := (original_factors _).2
    rw [orig]
    exact low_remainder _ _ hj
  obtain ⟨a,b,_,_⟩ := SecondPole.three_low_slots hy ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r
  rw [low 11 (by decide)] at a
  rw [low 10 (by decide)] at b
  let h := W.coeff 2/2
  let d := w.c-h*w.s
  have hk : 2*h=W.coeff 2 := by unfold h;ring
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have sc := scaled_divisions hc x ht
  have osc := scaled_displacements hc x ht h4 pole
  rw [oddScale_eq hc x ht h4 pole] at sc osc
  obtain ⟨_,t0,v0,p0,w0,l0,o0⟩ := sc
  have hr := osc.1
  obtain ⟨hs,_,_,hd,_⟩ := displacements hc x ht h4 pole
  have half {z : K} (hz : A.valuation (2*z)≤1) : A.valuation z≤1 := by
    rwa [map_mul,two,one_mul] at hz
  have hh : A.valuation h≤1 := half (by rw [hk]; exact (w0 2).1)
  have hd' : A.valuation d≤1 := by
    apply half
    rw [show 2*d=2*w.c-W.coeff 2*w.s by unfold d;rw [←hk];ring]
    exact hd
  have lim := row_limits A.valuation T V W L P (Y%ₘT) w.t w.c w.s w.r h
    (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn)) hc.small t0 v0 w0 l0 p0 o0
    h4 hk hd' hr hs a b
  have kh : known A τ D 0 h := by
    apply half_known hn ⟨hh,fun j => False.elim (by omega)⟩
    rw [hk]
    exact (hW.known_at 2).cast (by decide)
  have kd : known A τ D 0 d := even_coordinate hn hd' ⟨p0 8,hp8⟩ lim.2
  have kr : known A τ D 1 w.r := odd_coordinate hn hc.small kh ⟨p0 11,hp11⟩ hr lim.1
  exact ⟨kh,kd,kr⟩

#print axioms first_offsets
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
