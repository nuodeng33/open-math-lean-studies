import FirstPeakAbrupt

/-! The quartic controls both lower displacements on every chart with b or G a unit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] {A : ValuationSubring K}
    {w : RowInput K} {n : K}

theorem lens_of (hn : 1<A.valuation n) (ht : A.valuation w.t≤A.valuation n)
    (hs : A.valuation w.s≤A.valuation n) (hr : A.valuation w.r≤A.valuation n) :
    Lens A w n⁻¹ := by
  have pos := zero_lt_one.trans hn
  have nz := A.valuation.ne_zero_iff.mp pos.ne'
  have mul {x : K} (e : A.valuation x≤A.valuation n) :
      A.valuation (n⁻¹*x)≤1 := by
    rw [map_mul,map_inv₀]
    exact (inv_mul_le_iff₀ pos).mpr (by rw [mul_one];exact e)
  exact ⟨inv_ne_zero nz,by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hn,
    mul ht,mul hs,mul hr⟩

variable [CharZero K] [Algebra PencilField K] {Y : K[X]} (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (ht : 1<A.valuation w.t)
include h hc ht

theorem quartic (pivot : A.valuation w.b=1 ∨ A.valuation w.g=1) :
    Lens A w w.t⁻¹ ∧ w.t⁻¹*w.t=1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have p : red A w.b≠0 ∨ red A w.g≠0 := by
    exact pivot.imp (fun e t => ((red_vanish h.b).mp t).ne e)
      (fun e t => ((red_vanish h.g).mp t).ne e)
  have z0 := A.valuation.ne_zero_iff.mp (zero_lt_one.trans ht).ne'
  refine ⟨?_,inv_mul_cancel₀ z0⟩
  have not_largest {u : K} (y : u=w.s ∨ u=w.r)
      (a : A.valuation w.s≤A.valuation u) (b : A.valuation w.r≤A.valuation u) :
      A.valuation u≤A.valuation w.t := by
    by_contra! e
    have m := lens_of (ht.trans e) e.le a b
    have v : A.valuation u⁻¹*A.valuation w.t<1 := by
      rw [map_inv₀]
      exact (inv_mul_lt_iff₀ (zero_lt_one.trans (ht.trans e))).mpr (by rw [mul_one];exact e)
    have r : A.valuation (u⁻¹*u)=1 := by
      rw [inv_mul_cancel₀ (A.valuation.ne_zero_iff.mp (zero_lt_one.trans (ht.trans e)).ne'),map_one]
    refine abrupt_contradiction h hc m (by rw [map_mul];exact v) ?_ p
    rcases y with rfl|rfl
    · exact .inl r
    exact .inr r
  rcases le_total (A.valuation w.s) (A.valuation w.r) with a|a
  · have b := not_largest (Or.inr rfl) a le_rfl
    exact lens_of ht le_rfl (a.trans b) b
  have b := not_largest (Or.inl rfl) le_rfl a
  exact lens_of ht le_rfl b (a.trans b)

theorem ninth (a : A.valuation w.a<1) (b : w.b=1) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨m,t⟩ := quartic h hc ht (.inl (by rw [b,map_one]))
  have x := (red_vanish h.a).mpr a
  have y : red A w.b=1 := by rw [b,red_one]
  rcases lt_or_ge (A.valuation ((w.t⁻¹)^2*w.c)) 1 with q|q
  · exact thin_ninth h hc m t q x y
  exact thick h hc m t q (.inr ⟨x,y⟩)

theorem tenth (a : w.a=1) (b : A.valuation w.b<1) (g : A.valuation w.g=1) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨m,t⟩ := quartic h hc ht (.inr g)
  have x : red A w.a=1 := by rw [a,red_one]
  have y := (red_vanish h.b).mpr b
  have u : red A w.g≠0 := fun e => ((red_vanish h.g).mp e).ne g
  rcases lt_or_ge (A.valuation ((w.t⁻¹)^2*w.c)) 1 with q|q
  · exact thin_tenth h hc m t q x y u
  exact thick h hc m t q (.inl ⟨y,u⟩)

theorem fifth (a : A.valuation w.a<1) (b : A.valuation w.b<1) (g : A.valuation w.g=1) :
    A.valuation ((w.t⁻¹)^2*w.c)<1 ∧ A.valuation (w.t⁻¹*w.s)<1 ∧ A.valuation (w.t⁻¹*w.r)<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨m,t⟩ := quartic h hc ht (.inr g)
  have x := (red_vanish h.a).mpr a
  have y := (red_vanish h.b).mpr b
  have u : red A w.g≠0 := fun e => ((red_vanish h.g).mp e).ne g
  have q : A.valuation ((w.t⁻¹)^2*w.c)<1 := by
    by_contra! e
    exact thick h hc m t e (.inl ⟨y,u⟩)
  obtain ⟨s,r⟩ := thin_direction h hc m t q
  rw [x,mul_zero,zero_div] at s
  rw [y,mul_zero,zero_div] at r
  exact ⟨q,(red_vanish m.s).mp s,(red_vanish m.r).mp r⟩

#print axioms lens_of
#print axioms quartic
#print axioms ninth
#print axioms tenth
#print axioms fifth
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
