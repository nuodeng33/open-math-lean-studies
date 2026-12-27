import FirstPeakTieCarry
import FirstPeakTieEmpty
import FirstPeakTiedGrowth
import FirstPeakCompact

/-! Every surviving tied chart is bounded in all eleven coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Tie
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}

theorem eight [CharZero (ResidueField A)] {b : Division (ResidueField A)}
    (h : Model A.valuation Y w) (t : Trace A (point Y w) b)
    (hc : CenteredAtZero A.valuation) (hz : 1<A.valuation w.c)
    (hs : A.valuation w.s<1) (hr : A.valuation w.r<1)
    (hh : b.H≠0) (hu : A.valuation (w.c*(w.u-2*w.t))≤1)
    (a : neutral b 6=0 ∧ neutral b 5=0 ∧ neutral b 3=0 ∧ (pOf b.Y b.T).coeff 7=0) :
    Eight b (red A (w.c*w.x)) (red A (w.c*(w.u-2*w.t))) := by
  obtain ⟨_,m,n⟩ := carry_x h t hh
  obtain ⟨i,j,k,l⟩ := a
  have q (i : ℕ) (hi : i=6 ∨ i=5) :
      corrected b (red A (w.c*w.x)) (red A (w.c*(w.u-2*w.t))) i=0 := by
    have p := paired h i (by omega)
    dsimp only at p
    rw [ite_eq_right (by omega),mul_zero,add_zero] at p
    have u := (drift_read h t hc hz hs hr hh i (by omega)).add ((reads.of_le hu).mul (t.l i))
    have z := u.2.symm
    rw [←p,red_zero] at z
    dsimp only [corrected] at z ⊢
    linear_combination z
  exact ⟨i,j,k,l,sub_eq_zero.mpr m,by rw [n];ring,q 6 (by decide),q 5 (by decide)⟩

theorem bounded (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation) (tie : Tied A w)
    (ha : w.a=1) (hb : A.valuation w.b=1) : Compact A.valuation w := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨x,t,s,r,u⟩ := Wide.tied_bounds h hc tie ha hb
  refine (compact_iff _ _).mpr ⟨h.a,h.b,h.d,h.f,h.g,x,t,u,?_,s,r⟩
  by_contra! z
  obtain ⟨hs,hr,rows',k⟩ := specialize h hc t s r z
  let y := face A w
  have a : y.a=1 := tie.1
  have b : y.b≠0 := tie.2.1
  have hh : (trial ((X:(ResidueField A)[X])^32) y 0).H≠0 := by
    rw [(Head.main y 0).1,a]
    exact mul_ne_zero (by norm_num) b
  have v := carry_u h k hc z hs hr tie hh x t u
  have g := eight h k hc z hs hr hh v (conditions rows')
  have c : y.c=0 := red_zero _
  have i : y.s=0 := red_zero _
  have j : y.r=0 := red_zero _
  exact empty y _ _ a b rfl rfl c i j g

theorem residual {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (h : Passage A.valuation (original K σ) ρ)
    (ha : ((highCoeffs (original K σ).val).atScale ρ).a=1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b=1) :
    ∃ u : RowInput (peakK q), rows (X^32) u=0 ∧ u.a≠0 ∧ u.b≠0 := by
  have c := bounded (h.model hc) hc (h.tied hc hs hf ha hb).2 ha hb
  obtain ⟨w,e,m⟩ := h.descend hc hs c (.inl ha)
  exact ⟨w,e,fun z => ((m 0).mp z).ne ((congrArg A.valuation ha).trans (map_one _)),
    fun z => ((m 1).mp z).ne hb⟩

#print axioms eight
#print axioms bounded
#print axioms residual
end Tie
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
