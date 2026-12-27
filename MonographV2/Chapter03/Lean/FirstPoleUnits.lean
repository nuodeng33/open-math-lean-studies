import FirstPoleCaps
import SecondOriginalHighQuadratic
import FirstPoleDirection

/-! Recover P₁₁ and P₇ before reading the low displacement equations.
The seventh term uses the exact coefficient from the actual quotient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}
    [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem known_h (hn : τ≠0) (hs : A.valuation τ<1) {Y T : K[X]}
    (v : tracked A τ D (vOf Y T)) (w : tracked A τ D (wOf Y T)) :
    known A τ D 11 (hOf Y T) := by
  have two : known A τ D 0 2 := by
    rw [show (2:K)=1+1 by ring]
    exact (known.one A τ D).add hn (known.one A τ D)
  have a := (v.known_at 6).mul hn hs (w.known_at 1)
  have b := (v.known_at 5).mul hn hs (w.known_at 2)
  have c := (two.mul hn hs (w.known_at 2)).mul hn hs (w.known_at 1)
  exact (((v.known_at 3).sub hn (a.cast (by decide))).sub hn
    (b.cast (by decide))).add hn c |>.cast (by decide)

variable [CharZero K] [Algebra PencilField K]

theorem top_label (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ha : known A (parameter K) D 0 (origInput x.val).x)
    (v : tracked A (parameter K) D (secV (AffineB.F x.val) (origInput x.val)))
    (b : tracked A (parameter K) D (secW (AffineB.F x.val) (origInput x.val))) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    known A (parameter K) D 11 ((pOf Y T).coeff 11) := by
  have ok := sectionT_ok (AffineB.F_top x.val) (origInput x.val)
  dsimp only
  rw [ok.P11]
  exact ha.mul (parameter_ne K) hc.small (known_h (Y:=AffineB.F x.val)
    (T:=sectionT (AffineB.F x.val) (origInput x.val)) (parameter_ne K) hc.small v b)

theorem seventh_label (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ha : known A (parameter K) D 0 (origInput x.val).x)
    (v : tracked A (parameter K) D (secV (AffineB.F x.val) (origInput x.val)))
    (b : tracked A (parameter K) D (secW (AffineB.F x.val) (origInput x.val))) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    tracked A (parameter K) D (lOf Y T) →
    known A (parameter K) D 7 ((pOf Y T).coeff 7) := by
  intro w Y T l
  let τ := parameter K
  let P := pOf Y T
  let W := wOf Y T
  let V := vOf Y T
  let L := lOf Y T
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have a := high_eq_seven hy w
  have z : (secS Y w).coeff 7=0 := congrFun (original_rows x.val) 0
  have e : P.coeff 7=V.coeff 4*P.coeff 11-
      w.x*(L.coeff 3-W.coeff 2*L.coeff 5-W.coeff 1*L.coeff 6) := by
    change (secS Y w).coeff 7=P.coeff 7+
      w.x*(L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)-V.coeff 4*w.x*hOf Y T at a
    rw [show P.coeff 11=w.x*hOf Y T from ok.P11,
      show L.coeff 5=w.g from ok.L5,show L.coeff 6=w.f from ok.L6]
    rw [z] at a
    linear_combination -a
  have j1 := (b.known_at 2).mul hn hc.small (l.known_at 5)
  have j2 := (b.known_at 1).mul hn hc.small (l.known_at 6)
  have j := ((l.known_at 3).cast (j:=7) (by decide)).sub hn j1
  have e7 := (v.known_at 4).mul hn hc.small (top_label hc x ha v b)
  change known A τ D 7 (P.coeff 7)
  rw [e]
  exact known.sub hn (e7.cast (by decide)) (ha.mul hn hc.small (j.sub hn j2))

#print axioms known_h
#print axioms top_label
#print axioms seventh_label
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
