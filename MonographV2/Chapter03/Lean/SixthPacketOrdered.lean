import SixthPacketEvaluation

/-! Pull back an actual four-branch description of the specified center
to the original ordered fiber. The forward and reverse hypotheses are
geometric statements about the eleven equations. Neither counts points. -/
namespace MF25.ReflectionSixthPacket.Chart.Branches
open MultiplicationBudget PowerSeries
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000

variable {K E Γ : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field E] [CharZero E] [LinearOrderedCommGroupWithZero Γ]
    (d : Branches K) (ι : K⟦X⟧ →+* E) (hi : Function.Injective ι)
    (ν : Valuation E Γ) (y : AffineB.Labels E)

def GivesSolutions := ∀ s : SeriesSolutions d.T,
    let p := d.evaluate ι s
    center ν p.1 p.2 ∧ Genuine (NormalB.target y) (recover (d.direction ι) p.1 p.2)

def CoversCenter := ∀ Z a, Z≠0 → a.e≠0 → a.w≠0 → Rel (d.direction ι) Z a →
    center ν Z a → Genuine (NormalB.target y) (recover (d.direction ι) Z a) →
    ∃ i z, constantCoeff z=0 ∧ Z=ι z ∧ a=d.coordinates ι i z

abbrev Points :=
  ChartPoints (physical (NormalB.target y) (center ν) (d.direction ι)) (d.direction ι)

def point (hinj : Function.Injective ι) (forward : d.GivesSolutions ι ν y)
    (s : SeriesSolutions d.T) : d.Points ι ν y := by
  have hn := d.point_nonzero s
  have hZ := mapped_ne ι hinj hn
  have he := coordinate_ne ι hinj s.2.property.1 hn (d.eOrder s.1)
  have hw := coordinate_ne ι hinj s.2.property.1 hn (d.side_order s.1)
  have hr := (d.same_parameter ι hinj _ _ s.2.property.1 hn).mpr s.2.property.2
  exact ⟨d.evaluate ι s,hZ,he,hw,hr,hZ,he,hw,hr,forward s⟩

include hi in
theorem physical_equiv (forward : d.GivesSolutions ι ν y) (back : d.CoversCenter ι ν y) :
    Nonempty (d.Points ι ν y ≃ SeriesSolutions d.T) := by
  refine ⟨(Equiv.ofBijective (d.point ι ν y hi forward) ⟨?_,?_⟩).symm⟩
  · intro s t he
    exact d.evaluate_injective ι hi (congrArg Subtype.val he)
  · rintro ⟨⟨Z,a⟩,hZ,he,hw,hr,_,_,_,_,ha,hg⟩
    obtain ⟨i,z,hz,eq,ea⟩ := back Z a hZ he hw hr ha hg
    subst Z a
    have hn : z≠0 := by
      intro e
      apply hZ
      exact e ▸ map_zero ι
    have ht := (d.same_parameter ι hi i z hz hn).mp hr
    exact ⟨⟨i,z,hz,ht⟩,Subtype.ext rfl⟩

include hi in
theorem ordered_count [IsAlgClosed E] (f : Polynomial E) (hf : f.coeff 32≠0)
    (hy : AlgebraicIndependent ℚ y) (he : NormalB.normalized f=NormalB.target y)
    (h29 : y 29=d.direction ι)
    (forward : d.GivesSolutions ι ν y) (back : d.CoversCenter ι ν y) :
    Nat.card (d.Points ι ν y)=36 ∧ Nat.card (OrderedCenter ν (y 29) f hf y hy he)=12 := by
  have hh := d.direction_ne ι hi
  obtain ⟨matchPoints⟩ := d.physical_equiv ι hi ν y forward back
  let A := physical (NormalB.target y) (center ν) (d.direction ι)
  have hc : ClosedUnderRotation A := physical_closed _ _ _ hh (center_closed ν)
  have ht := packet_from_series d.v d.hv (fun i => (d.row i).w) (fun i => (d.row i).V)
    d.T d.side_order d.vOrder d.relation A _ hh hc matchPoints
  rw [h29,Nat.card_congr (orderedCenterEquiv ν _ hh f hf y hy he)]
  exact ht

#print axioms physical_equiv
#print axioms ordered_count
end
end MF25.ReflectionSixthPacket.Chart.Branches
