import FirstPoleProjectMap

/-! Separating the triangular coefficient of P. The remaining column
uses P only in degrees 11 and 8. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

def basePart (T V W L P : K[X]) (t d r h : K) :=
  let B := offset d r
  let A := C t*W+B
  let H := axis h
  let J := C (-(t*P.coeff 11))*X^3+C (-(t*(P.coeff 8-V.coeff 5*P.coeff 11))-r*P.coeff 11)
  2*H*B*V-(C (t^2)*W+C (2*t)*B)*H-C (2*t)*H*(A+L)
    +(T+A)*(C (P.coeff 11)*X)-H*J

theorem linear_split (T V W L P : K[X]) (t d r h : K) :
    linearPart T V W L P t d r h =
    basePart T V W L P t d r h - axis h * P := by
  unfold linearPart basePart
  dsimp only
  ring

theorem axis_coeff (P : K[X]) (h : K) (i : ℕ) (hi : 2 ≤ i) :
    (axis h*P).coeff i = P.coeff (i-2)+h*P.coeff i := by
  rw [axis,add_mul,coeff_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_left hi]

theorem known_axis (hτ : τ ≠ 0) {h : K} (a : known A τ D 0 h) :
    tracked A τ D (axis h) := by
  have h2 : known A τ D 2 1 := known.cast (by decide) (known.one A τ D)
  exact (show tracked A τ D (X^2) by simpa using h2.mono).add hτ a.C

theorem tracked_base (hτ : τ≠0) (hs : A.valuation τ<1)
    {T V W L P : K[X]} {t d r h : K}
    (t0 : tracked A τ D T) (v0 : tracked A τ D V)
    (w0 : tracked A τ D W) (l0 : tracked A τ D L)
    (e : known A τ D 11 (P.coeff 11)) (p : known A τ D 8 (P.coeff 8))
    (ht : known A τ D 0 t) (hd : known A τ D 0 d)
    (hr : known A τ D 1 r) (hh : known A τ D 0 h) :
    tracked A τ D (basePart T V W L P t d r h) := by
  have two : known A τ D 0 2 := by
    rw [show (2:K)=1+1 by ring]
    exact (known.one A τ D).add hτ (known.one A τ D)
  have B : tracked A τ D (offset d r) := by
    have rX : tracked A τ D (C r*X) := by simpa only [pow_one] using hr.mono
    exact rX.add hτ hd.C
  have hA := (ht.C.mul hτ hs w0).add hτ B
  have H := known_axis hτ hh
  have t2 : known A τ D 0 (2*t) := two.mul hτ hs ht
  have ts : known A τ D 0 (t^2) := by rw [pow_two];exact ht.mul hτ hs ht
  have K' := (ts.C.mul hτ hs w0).add hτ (t2.C.mul hτ hs B)
  have e1 : known A τ D 1 (P.coeff 11) := e.cast (by decide)
  have eX : tracked A τ D (C (P.coeff 11)*X) := by
    simpa only [pow_one] using e1.mono
  have U : known A τ D 0 (P.coeff 8-V.coeff 5*P.coeff 11) :=
    known.sub hτ (p.cast (by decide)) (((v0.known_at 5).mul hτ hs e).cast (by decide))
  have J0 : known A τ D 0 (-(t*(P.coeff 8-V.coeff 5*P.coeff 11))-r*P.coeff 11) :=
    known.sub hτ ((ht.mul hτ hs U).neg hτ) ((hr.mul hτ hs e).cast (by decide))
  have J3 : known A τ D 3 (-(t*P.coeff 11)) := ((ht.mul hτ hs e).neg hτ).cast (by decide)
  have J := J3.mono.add hτ J0.C
  have z : tracked A τ D 2 := by simpa only [map_ofNat] using two.C
  have x1 := ((z.mul hτ hs H).mul hτ hs B).mul hτ hs v0
  have x2 := K'.mul hτ hs H
  have x3 := (t2.C.mul hτ hs H).mul hτ hs (hA.add hτ l0)
  have x4 := (t0.add hτ hA).mul hτ hs eX
  exact (((x1.sub hτ x2).sub hτ x3).add hτ x4).sub hτ (H.mul hτ hs J)

#print axioms linear_split
#print axioms axis_coeff
#print axioms tracked_base
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
