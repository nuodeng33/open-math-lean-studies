import FirstPeakOcticMidFinalFit
import FirstPeakOcticJetReturnAlternatives

/-! Reduce the refined projection and read the eight remaining equations in the original residual characteristic. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)

namespace Refined
variable {K : Type} [Field K] {A : ValuationSubring K} {z : Point K}

def Rows (z : Point K) := ∀ i : Fin 14, selected i → eval z i.val=0

theorem pass (h : Integral A z) (e : ∀ i : Fin 14, selected i → A.valuation (eval z i.val)<1) :
    Rows (reduce A z) := by
  intro i hi
  have r : residue A (eval (integralPoint z h) i.val)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype _)<1
    rw [eval_map _ _ i,Jet.up]
    exact e i hi
  rwa [eval_map _ _ i,Jet.down] at r

variable [CharZero K]

theorem Rows.lift (r : Rows z) (g : z.g=1) (q : z.Q=1) (h : z.g=2*z.r)
    (n : 3*z.n=4*z.Q*z.g) :
    Middle.Lift z.a z.b z.f z.s z.x z.u z.v z.L z.P z.t := by
  have u : z.r=1/2 := by linear_combination (g-h)/2
  have j : z.n=4/3 := by rw [q,g] at n;linear_combination n/3
  have e0 : row11 z=0 := r 11 (by unfold selected;decide)
  have e1 : row12 z=0 := r 12 (by unfold selected;decide)
  have e2 : row13 z=0 := r 13 (by unfold selected;decide)
  have e3 : row3 z=0 := r 3 (by unfold selected;decide)
  have e4 : row4 z=0 := r 4 (by unfold selected;decide)
  have e5 : row5 z=0 := r 5 (by unfold selected;decide)
  have e7 : row7 z=0 := r 7 (by unfold selected;decide)
  have e8 : row8 z=0 := r 8 (by unfold selected;decide)
  simp only [row11,row12,row13,row3,row4,row5,row7,row8,g,q,u,j] at e0 e1 e2 e3 e4 e5 e7 e8
  exact ⟨by linear_combination e0/54,by linear_combination e2/54,
    by linear_combination e3/54,by linear_combination e4/54,
    by linear_combination e5/54,by linear_combination e8/54,
    by linear_combination e7/54,by linear_combination e1/54⟩

#print axioms pass
#print axioms Rows.lift
end Refined

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {y : K[X]} {w : RowInput K} {ρ l δ a b : K} {k : Reserve A.ValueGroup} {s : PairScale K}

theorem second (hc : CenteredAtZero A.valuation) (h : Profile A y w ρ l s k)
    (p : Aligned A.valuation (raw y w) s a b k)
    (i : Integral A (point (s.gauge a b) (raw y w)))
    (c : Center (reduce A (point (s.gauge a b) (raw y w))))
    (m : Measure A.valuation (point (s.gauge a b) (raw y w)) s.m δ (k.b/k.r^3)) :
    let z := bend (point (s.gauge a b) (raw y w)) s.m δ
    let j := reduce A z
    Integral A z ∧ Middle.Lift j.a j.b j.f j.s j.x j.u j.v j.L j.P j.t ∧ Visible j := by
  intro z j
  let d := s.gauge a b
  let X := raw y w
  have an : a≠0 := A.valuation.pos_iff.mp (p.av.symm ▸ k.a0)
  have bn : b≠0 := A.valuation.pos_iff.mp (p.bv.symm ▸ k.b0)
  have u : d.Valid X := h.view.valid an bn
  obtain ⟨F,b0⟩ := last_frame h.view p h.r h.wgt m
  have g := m.integral i
  have f := b0.fits u h.t h.odd g
  have r : Refined.Rows j := Refined.pass g (Refined.apply_orders
    (original_data h.model hc h.hd) u (A.valuation.pos_iff.mp m.pos) p.q f b0.weights)
  have jg : j.g=1 := by
    change red A (s.m*X 4/b)=1
    rw [←show b=s.m*X 4 from p.beq,div_self bn,red_one]
  have jq : j.Q=1 := by
    change red A (s.m*forceQ X/a)=1
    rw [←show a=s.m*forceQ X from p.aeq,div_self an,red_one]
  exact ⟨g,r.lift jg jq c.r c.n,m.visible⟩

#print axioms second
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Close the intermediate region at a retained odd place by the second-order equations. The equality of the two scales would contradict the original source sign. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)
open PencilTwist
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem exclude (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hq : retainedAway q) (hf : Odd (firstInertia q)) (h : Jet.Return.intermediate A σ) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨r,o,e,g,b⟩ := h
  let y := targetAt (original K σ) r
  let w := Peak.inputAt (original K σ) r
  let X := raw y w
  obtain ⟨s,t⟩ := ratios g.ht b
  obtain ⟨k,q0⟩ := prepare hc hs hq e g t
  obtain ⟨p,i,c⟩ := aligned hc hs hf t q0
  obtain ⟨δ,m⟩ := exists_measure q0.view p i c
  obtain ⟨j,f,u⟩ := second hc q0 p i c m
  let z := bend (point (s.gauge (s.m*forceQ X) (s.m*X 4)) X) s.m δ
  let l := reduce A z
  have eq : z.P=(s.m*w.g)^2/Critical.targetColumn y/δ^2 := by
    change s.m*(s.m*w.g)^2/(s.m*Critical.targetColumn y)/δ^2=_
    rw [mul_div_mul_left _ _ t.mn]
  apply Critical.no_lift hc hs hq e.passage e.d s.m δ (A.valuation.pos_iff.mp m.pos)
    l.a l.b l.f l.s l.x l.u l.v l.t
  change A.valuation ((s.m*w.g)^2/Critical.targetColumn y/δ^2)≤1 ∧
    A.valuation (s.m/δ)≤1 ∧
    Middle.Lift l.a l.b l.f l.s l.x l.u l.v (red A (s.m/δ))
      (red A ((s.m*w.g)^2/Critical.targetColumn y/δ^2)) l.t ∧
    (l.a≠0 ∨ l.b≠0 ∨ l.f≠0 ∨ l.s≠0 ∨ l.x≠0 ∨ l.u≠0 ∨ l.v≠0 ∨
      red A (s.m/δ)≠0 ∨ red A ((s.m*w.g)^2/Critical.targetColumn y/δ^2)≠0)
  rw [←eq]
  exact ⟨j.iP,j.iL,f,u⟩

theorem no_eighth (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hq : retainedAway q) (hf : Odd (firstInertia q)) (e : Eighth A (original K σ) ρ) : False :=
  exclude hc hs hq hf (Jet.Return.octic hc hs hf e hq)

theorem alternatives (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hq : retainedAway q) (hf : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ) (hn : ¬packet A.valuation (original K σ)) :
    At31 tiedPoint ∨ At31 leadingPoint := by
  rcases Jet.Return.alternatives hc hs hq hf h hn with a|a|a
  · exact .inl a
  · exact .inr a
  exact False.elim (exclude hc hs hq hf a)

#print axioms exclude
#print axioms no_eighth
#print axioms alternatives
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
