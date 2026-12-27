import FirstPeakOcticJetQuarticFar
import FirstPeakOcticJetRegular

/-! At a retained octic place the finite case is reduced to the two affine tests. A pole must satisfy the strict intermediate constant inequalities or the full vanishing pattern on the deep chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (η)
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {w : RowInput K} {y : K[X]} {ρ : K}
    {q : FirstPlaces} {σ : FirstEmb K}

def Deep (A : ValuationSubring K) (y : K[X]) (w : RowInput K) (ρ : K) : Prop :=
  1<A.valuation ((w.t⁻¹)^2*w.c) ∧ ∃ a b x, Selected A y w ρ a b ∧
    Incoming A y w a b x ∧ FarLimit (reduce A (view y w a b x)) (red A (η y w/(a*b)))

def Middle (A : ValuationSubring K) (w : RowInput K) : Prop :=
  1<A.valuation (w.t⁻¹*w.c) ∧ A.valuation ((w.t⁻¹)^2*w.c)<1

theorem zones (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (e : Eighth A (original K σ) ρ) (hq : retainedAway q) :
    let w := Peak.inputAt (original K σ) ρ
    let y := targetAt (original K σ) ρ
    (Free A w ∧ Affine (red A w.x) (red A w.t) (red A w.c)) ∨
      ∃ o, Growth A y w o ∧ (Middle A w ∨ Deep A y w ρ) := by
  let v := A.valuation
  let w := Peak.inputAt (original K σ) ρ
  let y := targetAt (original K σ) ρ
  let h := e.passage
  have m := h.model hc
  have p := Force.original_powers hc h
  rcases Force.tests hc hs hq hf e with ⟨ht,_⟩|⟨o,g,_,base,large⟩
  · exact .inl (regular hc hs hf e hq ht)
  refine .inr ⟨o,g,?_⟩
  rcases lt_or_ge (v ((w.t⁻¹)^2*w.c)) 1 with k|k
  · left
    refine ⟨lt_of_not_ge (fun c => ?_),k⟩
    have f : Force.DirectionTest A y (shifted w w.t⁻¹) ρ 1 := by
      have u : shifted (shifted w w.t⁻¹) 1=shifted w w.t⁻¹ := by simp [shifted]
      exact ⟨by rw [u];exact base.first,by rw [u];exact base.second,by rw [u];exact base.split⟩
    have ws : v (y.coeff 29)<v ρ^3 := by
      rw [show v (y.coeff 29)=v ρ^3*v (parameter K) from Direction.odd_value h hc 29 (by decide)]
      exact mul_lt_of_lt_one_right (pow_pos (v.pos_iff.mpr h.nz) _) hc.small
    obtain ⟨a,b,d⟩ := amplitudes p h.nz ws f
    exact short_impossible hc h.coefficient p m e.d g.ht d c
  obtain ⟨a,b,d⟩ := amplitudes_at hc h (large k)
  rcases k.eq_or_lt with j|j
  · exact False.elim (tall_impossible hc h.coefficient p m e.d g.ht d j.symm)
  obtain ⟨x,i,r⟩ := far hc h.coefficient p m e.d g.ht d j
  exact .inr ⟨j,a,b,x,d,i,r⟩

#print axioms Deep
#print axioms Middle
#print axioms zones
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! On the large-constant boundary both actual heads attain their companion bounds. The centered target coefficient has full mixed norm and the exact mixed cancellation is strict. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (η)
variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} [CharZero (ResidueField A)] {y : K[X]} {w : RowInput K}
    {ρ a b x : K}

omit [CharZero K] in
theorem far_sizes (f : Basis A y w ρ a b) (h : Incoming A y w a b x)
    (g : FarLimit (reduce A (view y w a b x)) (red A (η y w/(a*b)))) :
    let v := A.valuation
    v (Force.evenHead y w)=v a ∧ v (Force.oddHead y w)=v b ∧
    v (Force.signal y)=v a*v b ∧ v (Force.valueH y w)<v a*v b := by
  let v := A.valuation
  let q := view y w a b x
  let t := reduce A q
  have e : Integral A q := h.fit
  obtain ⟨nb,na,_,_,_,_,_,_,_,_,n⟩ := g
  have f0 : t.n≠0 := by
    rw [show t.n= -120*t.a*t.b from n]
    exact mul_ne_zero (mul_ne_zero (by norm_num) na) nb
  have eh : v (Force.evenHead y w/a)=1 := unit_read (reads.of_le e.ia) na
  have oh : v (Force.oddHead y w/b)=1 := unit_read (reads.of_le e.ib) nb
  have mh : v (Force.signal y/(a*b))=1 := unit_read (reads.of_le e.iN) f0
  have pos := mul_pos f.sizes.up f.sizes.vp
  rw [map_div₀,div_eq_one_iff_eq f.sizes.up.ne'] at eh
  rw [map_div₀,div_eq_one_iff_eq f.sizes.vp.ne'] at oh
  rw [map_div₀,map_mul,div_eq_one_iff_eq pos.ne'] at mh
  refine ⟨eh,oh,mh,?_⟩
  let p := integralPoint q e
  have l : residue A (120*p.a*p.b+p.n)=0 := by
    rw [map_add,map_mul,map_mul,map_ofNat]
    change 120*(move (residue A) p).a*(move (residue A) p).b+(move (residue A) p).n=0
    unfold p
    rw [down,n]
    ring
  rw [residue_eq_zero_iff,A.valuation_lt_one_iff] at l
  change v (A.subtype (120*p.a*p.b+p.n))<1 at l
  rw [map_add,map_mul,map_mul,map_ofNat] at l
  have r : v (120*q.a*q.b+q.n)<1 := l
  change v (120*(InverseX.point y w a b).a*(InverseX.point y w a b).b+
    (InverseX.point y w a b).n)<1 at r
  rw [InverseX.head_identity,map_div₀,map_mul,div_lt_one₀ pos] at r
  exact r

#print axioms far_sizes
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
