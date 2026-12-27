import FirstPeakOcticJetPattern
import FirstPeakOcticJetApplied
import FirstPeakOcticForceChoice
import FirstPeakOcticJetResidue
import FirstPeakOcticPairedFlip

/-! Actual representatives of the two companion norms in the original valued field. The target bound is strict since the first parameter is small. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare Rates
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : K[X]} {w : RowInput K} {ρ a b : K}

def Selected (A : ValuationSubring K) (y : K[X]) (w : RowInput K) (ρ a b : K) :=
  Pattern (A.valuation ρ) (A.valuation (y.coeff 29))
    (left A.valuation y w) (right A.valuation y w) (A.valuation a) (A.valuation b)

omit [CharZero K] in
theorem selected_basis (m : Selected A y w ρ a b) (p : Force.Powers A y ρ) :
    Basis A y w ρ a b := by
  unfold Selected at m
  have h := m.even
  have k := m.odd
  rw [left,max_le_iff,max_le_iff] at h
  rw [right,max_le_iff,max_le_iff] at k
  exact ⟨p,m.frame,h.1,k.1,h.2.1,k.2.1,h.2.2,k.2.2⟩

omit [CharZero K] in
theorem amplitudes (p : Force.Powers A y ρ) (hn : ρ≠0)
    (ws : A.valuation (y.coeff 29)<A.valuation ρ^3)
    (m : Force.DirectionTest A y w ρ 1) : ∃ a b, Selected A y w ρ a b := by
  let v := A.valuation
  have s : shifted w 1=w := by simp [shifted]
  obtain ⟨u,b,h⟩ := m
  rw [s] at u b h
  have choose (i j : K) : ∃ k, v k=max (v i) (v j) := by
    rcases le_total (v i) (v j) with e|e
    · exact ⟨j,(max_eq_right e).symm⟩
    exact ⟨i,(max_eq_left e).symm⟩
  obtain ⟨a0,ra⟩ := choose w.f w.s
  obtain ⟨b0,rb⟩ := choose w.g w.r
  obtain ⟨sa,ua⟩ := choose (Force.evenHead y w) a0
  obtain ⟨sb,ub⟩ := choose (Force.oddHead y w) b0
  rw [ra] at ua
  rw [rb] at ub
  change v sa=left v y w at ua
  change v sb=right v y w at ub
  have t := pattern (v.pos_iff.mpr hn) (v.pos_iff.mpr p.positive) p.rho ws u b h
  rcases t with t|t|t|t
  · refine ⟨sa,sb,?_⟩
    rw [Selected,ua,ub];exact t
  · refine ⟨sa,y.coeff 29*sa^2,?_⟩
    rw [Selected,map_mul,map_pow,ua];exact t
  · refine ⟨sb^2,sb,?_⟩
    rw [Selected,show v (sb^2)=v sb^2 from map_pow _ _ _,ub];exact t
  refine ⟨ρ^6,sb,?_⟩
  rw [Selected,show v (ρ^6)=v ρ^6 from map_pow _ _ _,ub]
  exact t

variable [Algebra PencilField K]
    {σ : FirstEmb K} (hc : CenteredAtZero A.valuation)
    (h : Passage A.valuation (original K σ) ρ)

include hc h in
theorem amplitudes_at :
    let y := targetAt (original K σ) ρ
    let w := Peak.inputAt (original K σ) ρ
    Force.DirectionTest A y w ρ 1 → ∃ a b, Selected A y w ρ a b := by
  intro y w m
  apply amplitudes (Force.original_powers hc h) h.nz _ m
  have e : A.valuation (y.coeff 29)=A.valuation ρ^3*A.valuation (parameter K) :=
    Direction.odd_value h hc 29 (by decide)
  rw [e]
  exact mul_lt_of_lt_one_right (pow_pos (A.valuation.pos_iff.mpr h.nz) _) hc.small

#print axioms selected_basis
#print axioms amplitudes
#print axioms amplitudes_at
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The three forcing columns and the triangular correction all acquire explicit norms after normalization. The estimates hold even when one of the two coordinate triples vanishes. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}
    (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (z : Basis A y w ρ a b)

def chart (y : K[X]) (w : RowInput K) (a b : K) :=
  Paired.normalized (principal (bare y w)) a b

include hc source z
theorem ratios :
    let p := chart y w a b
    let v := A.valuation
    v p.P=v b^2/v a ∧ v p.Q=v ρ^6/v a ∧
    v p.L=v (y.coeff 29)*v a^2/v b ∧ v p.Z=v ρ^6/v a := by
  let v := A.valuation
  let t := principal (bare y w)
  obtain ⟨l,q⟩ := correction_size hc z.powers w
  change v (b^2*1/a)=_ ∧ v (t.Q/a)=_ ∧ v (a^2*t.L/b)=_ ∧ v (t.Z/a)=_
  rw [mul_one,map_div₀,map_pow,map_div₀,label_size hc w source,map_div₀,map_mul,map_pow,l,
    mul_comm (v a^2),map_div₀,q]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem chart_bounds (k : Free A w) : Integral A (chart y w a b) := by
  let v := A.valuation
  have d := z.sizes
  have pow : v ρ^6≤v a := (pow_mul (v ρ) 2 3).le.trans d.base
  have div {x q : K} (p : 0<v q) (h : v x≤v q) : v (x/q)≤1 := by
    rw [map_div₀,div_le_one₀ p]
    exact h
  obtain ⟨p,q,l,m⟩ := ratios hc source z
  refine ⟨k.x,k.t,k.c,(map_one _).le,k.u,div d.up z.ea,div d.up z.ef,div d.up z.es,
    div d.vp z.eb,div d.vp z.eg,div d.vp z.er,?_,?_,?_,?_,?_⟩
  · change v (Force.signal y/(a*b))≤1
    rw [map_div₀,z.powers.lower,map_mul,div_le_one₀ (mul_pos d.up d.vp)]
    exact d.signal
  · rw [p,div_le_one₀ d.up];exact d.pair
  · rw [q,div_le_one₀ d.up];exact pow
  · rw [l,div_le_one₀ d.vp,mul_comm];exact d.swap
  rw [m,div_le_one₀ d.up]
  exact pow

theorem principal_zero [CharZero (ResidueField A)] (k : Free A w)
    (m : Model A.valuation y w) (hd : w.d=1) :
    Paired.Zero (reduce A (chart y w a b)) :=
  limit hc _ (chart_bounds hc source z k) (applied hc z k m hd)

#print axioms ratios
#print axioms chart_bounds
#print axioms principal_zero
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The active odd direction is recovered from the original attaining triple. On the opposite scale the roles are exchanged and only the swapped cubic column remains. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual
variable {K : Type} [Field K] {A : ValuationSubring K}

def Oriented (z : Paired.Point K) : Prop :=
  (z.L=0 ∧ Axes z.a z.f z.s z.b z.g z.r z.n z.P z.Q) ∨
  (z.P=0 ∧ z.Q=0 ∧ z.Z=0 ∧ Axes z.b z.g z.r z.a z.f z.s z.n z.L 0)

theorem primitive {i j k d : K} (dn : 0<A.valuation d)
    (m : max (A.valuation i) (max (A.valuation j) (A.valuation k))=A.valuation d) :
    red A (i/d)≠0 ∨ red A (j/d)≠0 ∨ red A (k/d)≠0 := by
  let v := A.valuation
  have u (t : K) (e : v t=v d) : red A (t/d)≠0 := by
    have h : v (t/d)=1 := by rw [map_div₀,e,div_self dn.ne']
    exact fun s => h.ge.not_gt ((red_vanish h.le).mp s)
  rcases le_total (max (v j) (v k)) (v i) with a|a
  · rw [max_eq_left a] at m
    exact .inl (u i m)
  rw [max_eq_right a] at m
  rcases le_total (v k) (v j) with b|b
  · rw [max_eq_left b] at m
    exact .inr (.inl (u j m))
  rw [max_eq_right b] at m
  exact .inr (.inr (u k m))

variable [CharZero K] [Algebra PencilField K]
    {y : K[X]} {w : RowInput K} {ρ a b : K}
    (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (m : Selected A y w ρ a b) (k : Free A w)
include hc source p m k

theorem active : Oriented (reduce A (chart y w a b)) := by
  let v := A.valuation
  let r := chart y w a b
  let z := reduce A r
  have d := selected_basis m p
  have y0 := chart_bounds hc source d k
  obtain ⟨up,uq,ul,uz⟩ := ratios hc source d
  have cp : z.P=0 ↔ v b^2<v a := by
    change red A (chart y w a b).P=0 ↔ _
    rw [red_vanish y0.iP,up,div_lt_one₀ d.sizes.up]
  have cq : z.Q=0 ↔ v ρ^6<v a := by
    change red A (chart y w a b).Q=0 ↔ _
    rw [red_vanish y0.iQ,uq,div_lt_one₀ d.sizes.up]
  have cl : z.L=0 ↔ v (y.coeff 29)*v a^2<v b := by
    change red A (chart y w a b).L=0 ↔ _
    rw [red_vanish y0.iL,ul,div_lt_one₀ d.sizes.vp]
  have cz : z.Z=0 ↔ v ρ^6<v a := by
    change red A (chart y w a b).Z=0 ↔ _
    rw [red_vanish y0.iZ,uz,div_lt_one₀ d.sizes.up]
  have head (h : left v y w=v a) : z.a≠0 ∨ z.f≠0 ∨ z.s≠0 :=
    primitive (i:=Force.evenHead y w) (j:=w.f) (k:=w.s) d.sizes.up h
  have leg (h : right v y w=v b) : z.b≠0 ∨ z.g≠0 ∨ z.r≠0 :=
    primitive (i:=Force.oddHead y w) (j:=w.g) (k:=w.r) d.sizes.vp h
  change Oriented z
  unfold Selected at m
  rcases m.directions with ⟨h,l,e⟩|⟨h,l,u,s⟩
  · left
    refine ⟨cl.mpr l,leg h,?_,?_⟩
    · rcases e with ⟨t,_,_⟩|⟨t,_⟩|⟨_,t⟩
      · rcases head t with i|i|i
        · exact .inl i
        · exact .inr (.inl i)
        exact .inr (.inr (.inl i))
      · exact .inr (.inr (.inr (.inr (.inl (fun f => t.ge.not_gt (cp.mp f))))))
      exact .inr (.inr (.inr (.inr (.inr (fun f => t.ge.not_gt (cq.mp f))))))
    rcases e with ⟨_,t,_⟩|⟨_,t⟩|⟨t,_⟩
    · rw [cp.mpr t,zero_mul]
    · rw [cq.mpr t,mul_zero]
    rw [cp.mpr t,zero_mul]
  exact .inr ⟨cp.mpr u,cq.mpr s,cz.mpr s,head h,
    .inr (.inr (.inr (.inr (.inl (fun f => l.ge.not_gt (cl.mp f)))))),mul_zero _⟩

#print axioms primitive
#print axioms active
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
